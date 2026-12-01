"""Follow the release LLVM values used to form a cached publication option."""

import re
import runpy
from functools import lru_cache
from pathlib import Path


INDICES = runpy.run_path(str(Path(__file__).with_name("publication_indices_llvm.py")))


REG = r'%[\w.-]+'
SIZE = r'i(?:32|64)'
VECTOR = r'<(?:(?:8|16) x i8|[48] x i32|4 x i64)>'
COPY = re.compile(rf'(?:tail )?call void @llvm\.(?:memcpy|memmove)\.p0\.p0\.({SIZE})'
                  rf'\(ptr [^,]+ ({REG}), ptr [^,]+ ({REG}), \1 (\d+), i1 false\)')
STORE = re.compile(rf'store (i(?:8|16|32|64)|{VECTOR}) ({REG}|-?\d+), ptr ({REG}), align \d+')
CALL = re.compile(rf'(?:tail )?(?:call|invoke) (?:fastcc )?void @([\w.]+)\((.*)\)')
SCALAR_RESULTS = (
    '4xmss9xmss_node', '4fors9fors_node', '4fors11fors_sk_gen', '4hash11thash_short',
    '9shake_ops9xmss_node', '9shake_ops18fors_node_portable', '9shake_ops11fors_sk_gen',
    '4simd9xmss_node',
)
PACKED_RESULTS = (
    '4simd16fors_group_level', '4simd10fors_nodes',
    '4simd12fors_secrets', '4simd5short',
)
SCALAR_PERMUTE = ('8shake2567permute','7prehash21keccak_f1600_portable')
PACKED_PERMUTE = ('4sha37permute','8parallel5mixed7permute')


class PayloadFlow:
    def __init__(self,blocks,target,width):
        self.width = width
        self.cell_width = width+(8 if target.endswith('apple-darwin') else 4)
        self.word = 'i32' if target.startswith('i686-') else 'i64'
        self.pointer_bytes = 4 if self.word=='i32' else 8
        self.packed_target = target.startswith(('x86_64-','aarch64-'))
        self.little = not target.startswith('powerpc64-')
        self.blocks = {name:tuple(line.split(', !',1)[0].strip() for line in block.splitlines()
                                  if line.strip() and not line.lstrip().startswith(';'))
                       for name,block in blocks.items()}
        self.defs = {}
        self.location = {}
        self.parents = {name:set() for name in blocks}
        self.group_lanes = {}
        for name,lines in self.blocks.items():
            for pos,line in enumerate(lines):
                definition = re.fullmatch(rf'({REG}) = (.*)',line)
                if definition:
                    self.defs[definition[1]] = definition[2]
                    self.location[definition[1]] = name,pos
                for dest in re.findall(r'\blabel %([\w.-]+)',line):
                    self.parents[dest].add(name)

    @lru_cache(maxsize=16384)
    def pointer(self,name):
        gep = re.fullmatch(rf'getelementptr(?: inbounds)?(?: nuw)? (i8|\[\d+ x i8\]), '
                           rf'ptr ({REG}), {self.word} ({REG}|-?\d+)',self.defs.get(name,''))
        if not gep:
            return name,0
        base,offset = self.pointer(gep[2])
        if offset is None or gep[3].startswith('%'):
            return base,None
        factor = int(gep[1].split()[0][1:]) if gep[1].startswith('[') else 1
        return base,offset+factor*int(gep[3])

    def allocation(self,root):
        match = re.fullmatch(r'alloca \[(\d+) x i8\], align \d+',self.defs.get(root,''))
        if not match:
            raise ValueError(f'cached digest pointer is not a checked local allocation: {root}')
        return int(match[1])

    def call_pointer(self,line):
        call = CALL.match(line)
        if call:
            first_arg = re.sub(r'captures\([^)]*\)', '',call[2]).split(',')[0]
            param = re.fullmatch(rf'ptr (.* )?({REG})',first_arg)
            if param:
                return call[1],param[2],first_arg
        return None

    def write_to(self,line,root):
        move = COPY.fullmatch(line)
        put = STORE.fullmatch(line)
        if move or put:
            operand,size = (move[2],int(move[4])) if move else (put[3],type_size(put[1]))
            base,offset = self.pointer(operand)
            return (offset,size) if base==root else None
        if re.search(r'\b(?:call|invoke)\b',line):
            if re.search(r'@llvm\.(?:assume|dbg\.)',line):
                return None
            normalized = re.sub(r'captures\([^)]*\)', '',line)
            for annotations,operand in re.findall(rf'(?:\(|, )ptr ([^%,]*?)({REG})(?=,|\))',normalized):
                if 'readonly' not in annotations.split() and self.pointer(operand)[0]==root:
                    return None,None
        elif re.search(r'\b(?:store|atomicrmw|cmpxchg)\b',line):
            if any(self.pointer(dest)[0]==root for dest in re.findall(rf'\bptr ({REG})',line)):
                return None,None
        return None

    def last_stores(self,root,start,end,block,before):
        """Every backwards route stops at the first operation that can write the source."""
        pending = [(block,before)]
        visited = set()
        found = set()
        while pending:
            name,limit = pending.pop()
            if (name,limit) in visited:
                continue
            visited.add((name,limit))
            for pos in reversed(range(limit)):
                line = self.blocks[name][pos]
                writes = self.write_to(line,root)
                if writes is None:
                    continue
                offset,size = writes
                if offset is not None and size is not None and (offset+size<=start or offset>=end):
                    continue
                found.add((name,pos,line))
                break
            else:
                if not self.parents[name]:
                    raise ValueError('cached digest read reaches entry without a producer')
                pending.extend((parent,len(self.blocks[parent])) for parent in self.parents[name])
        if not found:
            raise ValueError('cached digest read has no reaching producer')
        return found

    def read_field(self,value,kind,base,offset):
        if self.field(value,kind)!=(base,offset):
            raise ValueError(f'cached publication reads the wrong {kind} field at byte {offset}')

    def field(self,value,kind):
        addr = self.load_address(value,kind)
        field = re.fullmatch(rf'getelementptr inbounds nuw i8, ptr ({REG}), {self.word} (\d+)',
                             self.defs.get(addr,''))
        return (field[1],int(field[2])) if field else (addr,0)

    def through(self,block,required):
        pending = [block]
        visited = set()
        while pending:
            name = pending.pop()
            if name==required or name in visited:
                continue
            visited.add(name)
            if not self.parents[name]:
                raise ValueError('cached grouped publication can skip its job dispatch')
            pending.extend(self.parents[name])

    def below(self,block,index,vector):
        (guard,) = self.parents[block]
        cond,success,_ = self.branch(guard)
        match = self.expect(rf'icmp ult {self.word} {re.escape(index)}, ({REG})',
                            self.defs[cond],'cached vector bound')
        self.read_field(match[1],self.word,vector,2*self.pointer_bytes)
        if success!=block:
            raise ValueError('cached group dereference uses the out-of-range edge')

    @lru_cache(maxsize=128)
    def ticket(self,job):
        job_size = 16 if self.word=='i32' else 24
        packed = self.expect(rf'getelementptr inbounds nuw \[{job_size} x i8\], ptr ({REG}), {self.word} ({REG})',
                             self.defs[job],'cached packed job address')
        queue,offset = self.load(packed[1],'ptr')
        if offset!=self.pointer_bytes:
            raise ValueError('cached job vector uses the wrong data field')
        self.read_field(queue,'ptr','%_1',self.pointer_bytes)
        dispatch,_ = self.location[job]
        claims = self.phi(packed[2])
        if claims.keys()!=self.parents[dispatch]:
            raise ValueError('cached job indices do not come from both ticket edges')
        for incoming,index in claims.items():
            claim = self.expect(rf'atomicrmw add ptr ({REG}), {self.word} 1 monotonic, align {self.pointer_bytes}',
                                self.defs[index],'cached relaxed ticket claim')
            self.read_field(claim[1],'ptr','%_1',0)
            if self.blocks[incoming][-1]==f'br label %{dispatch}':
                self.below(incoming,index,queue)
            else:
                cond,success,_ = self.branch(incoming)
                bound = self.expect(rf'icmp ult {self.word} {re.escape(index)}, ({REG})',
                                    self.defs[cond],'cached repeated ticket bound')
                self.read_field(bound[1],self.word,queue,2*self.pointer_bytes)
                if success!=dispatch:
                    raise ValueError('cached ticket backedge uses the out-of-range claim')
        switch = '\n'.join(self.blocks[dispatch])
        arms = self.expect(rf'[\s\S]*\nswitch i32 ({REG}), label %[\w.-]+ \[\n'
                           r'i32 0, label %([\w.-]+)\ni32 1, label %([\w.-]+)\n'
                           r'i32 2, label %([\w.-]+)\n\]',switch,'cached job variant switch')
        self.read_field(arms[1],'i32',job,0)
        return dispatch, arms[2], arms[3], arms[4]

    def below_active(self,block,dispatch,job,lane):
        # Try every active count for which this lane is out of range.
        # Only the conditionals proved to test this ticket's active field
        # prune the search. All other control-flow edges remain possible.
        for active in range(lane+1):
            pending,visited = [block],set()
            while pending:
                name = pending.pop()
                if name==dispatch:
                    raise ValueError('cached packed publication can reach an inactive lane')
                if name in visited:
                    continue
                visited.add(name)
                for parent in self.parents[name]:
                    branch = re.fullmatch(rf'br i1 ({REG}), label %([\w.-]+), label %([\w.-]+)',
                                          self.blocks[parent][-1])
                    test = (re.fullmatch(rf'icmp (eq|ne|ult|ule|ugt|uge) i64 ({REG}), (\d+)',
                                         self.defs.get(branch[1],'')) if branch else None)
                    if test and self.defs.get(test[2],'').startswith('load i64,'):
                        if self.field(test[2],'i64')==(job,16):
                            right = int(test[3])
                            outcomes = {'eq':active==right,'ne':active!=right,'ult':active<right,
                                        'ule':active<=right,'ugt':active>right,'uge':active>=right}
                            if branch[2 if outcomes[test[1]] else 3]!=name:
                                continue
                    pending.append(parent)

    def small_height(self,job,height,next_height):
        header,_ = self.location[height]
        incoming = self.phi(height)
        (entry,) = [block for block,value in incoming.items() if value=='0']
        (latch,) = [block for block,value in incoming.items() if value==next_height]
        if self.parents[header]!={entry,latch} or self.blocks[entry][-1]!=f'br label %{header}':
            raise ValueError('cached FORS small rows do not start at height zero')
        (guard,) = self.parents[entry]
        nonzero,_,entered = self.branch(guard)
        cutoff = self.expect(rf'icmp eq i32 ({REG}), 0',self.defs[nonzero],
                             'cached FORS small nonempty range')[1]
        self.read_field(cutoff,'i32',job,4)
        done,_,again = self.branch(latch)
        limit = self.expect(rf'icmp eq i64 {re.escape(next_height)}, ({REG})',
                            self.defs[done],'cached FORS small height limit')[1]
        self.expect(rf'zext i32 {re.escape(cutoff)} to i64',self.defs[limit],
                    'cached FORS small cutoff extension')
        if entered!=entry or again!=header:
            raise ValueError('cached FORS small row loop uses the wrong cutoff edge')

    def lane_destination(self,slot,block,root,lane,lanes,role,producer=None,permutes=None):
        cell = self.expect(rf'getelementptr inbounds nuw \[{self.cell_width} x i8\], ptr ({REG}), i64 ({REG})',
                           self.defs[slot],'cached FORS cell address')
        vector,offset = self.load(cell[1],'ptr')
        if offset!=8:
            raise ValueError('cached FORS cell uses the wrong vector data field')
        self.read_field(vector,'ptr','%_1',80)
        self.below(block,cell[2],vector)
        index = cell[2]
        if role!='secret':
            correction,index = self.expect(rf'add i64 ({REG}), ({REG})',self.defs[index],
                                           'cached FORS node correction').groups()
            height = self.expect(rf'add nuw nsw i64 ({REG}), 1',self.defs[correction],
                                 'cached FORS node height plus one')[1]
        stride,tree = self.expect(rf'mul i64 ({REG}), ({REG})',self.defs[index],
                                  'cached FORS row stride').groups()
        stride_ref,offset = self.load(stride,'i64')
        if offset!=0:
            raise ValueError('cached FORS row stride is displaced')
        self.read_field(stride_ref,'ptr','%_1',72)
        first = tree
        if lane:
            first = self.expect(rf'add(?: nuw)? i64 ({REG}), {lane}',self.defs[tree],
                                'cached digest lane and target tree displacement')[1]
        job,offset = self.field(first,'i64')
        if offset!=8:
            raise ValueError('cached FORS job first tree is read at the wrong offset')
        dispatch,_,level_arm,small_arm = self.ticket(job)
        self.through(block,level_arm if role=='level' else small_arm)
        self.below_active(block,dispatch,job,lane)
        if role!='secret':
            INDICES['check_node_context'](self,producer,COPY)
        if role=='level':
            h = self.expect(rf'zext i32 ({REG}) to i64',self.defs[height],'cached FORS job height')[1]
            self.read_field(h,'i32',job,4)
            if 'fors_group_level' in producer[2]:
                INDICES['check_group_call'](self,producer[2],first,h,job)
            else:
                INDICES['check_lane'](self,producer,lane,lanes,first,h,job=job)
        elif role=='small':
            h, = re.findall(rf'\bi32 noundef ({REG})\)$',producer[2])
            self.expect(rf'trunc nuw i64 {re.escape(height)} to i32',self.defs[h],
                        'cached FORS small producer height')
            self.small_height(job,height,correction)
            INDICES['check_lane'](self,producer,lane,lanes,first,h,job=job)
        elif producer is not None:
            INDICES['check_secret_call'](self,producer,lane,lanes,first,job,COPY)
        else:
            INDICES['check_secret_state'](self,permutes,root,lane,lanes,first,job)
        seen = self.group_lanes.setdefault((root,role,lanes),set())
        if lane in seen:
            raise ValueError('cached packed lane is used more than once in its emitted group')
        seen.add(lane)

    def finish(self):
        for (_,_,count),seen in self.group_lanes.items():
            if seen!=set(range(count)):
                raise ValueError('cached packed group does not route every emitted lane')

    def scalar_loop(self,block,cursor,job,limit_kind,limit_byte):
        header,_ = self.location[cursor]
        incoming = self.phi(cursor)
        (entry,) = [name for name,value in incoming.items() if value=='0']
        (latch,following), = [(name,value) for name,value in incoming.items() if name!=entry]
        self.expect(rf'add nuw(?: nsw)? {self.word} {re.escape(cursor)}, 1',
                    self.defs[following],'cached scalar loop increment')
        if self.parents[header]!={entry,latch} or self.blocks[entry][-1]!=f'br label %{header}':
            raise ValueError('cached scalar rerouting loop does not start at zero')
        (guard,) = self.parents[entry]
        nonzero,_,entered = self.branch(guard)
        limit = self.expect(rf'icmp eq {limit_kind} ({REG}), 0',self.defs[nonzero],
                            'cached scalar nonempty range')[1]
        self.read_field(limit,limit_kind,job,limit_byte)
        done,_,again = self.branch(latch)
        end = self.expect(rf'icmp eq {self.word} {re.escape(following)}, ({REG})',self.defs[done],
                          'cached scalar loop limit')[1]
        if limit_kind!=self.word:
            self.expect(rf'zext i32 {re.escape(limit)} to i64',self.defs[end],'cached scalar cutoff extension')
        elif end!=limit:
            raise ValueError('cached scalar loop uses a different limit at its latch')
        if entered!=entry or again!=header:
            raise ValueError('cached scalar loop can run outside its ticket range')
        self.through(block,header)

    def scalar_producer(self,sources,kind):
        markers = {'xmss':('9xmss_nodeKj',),
                   'node':('9fors_nodeKj','18fors_node_portableKj'),
                   'secret':('11fors_sk_genKj','11thash_shortKj')}
        if (not sources and kind!='secret'
                or any(not any(marker in callee for marker in markers[kind]) for callee,_ in sources)):
            raise ValueError(f'cached scalar {kind} cell does not receive its producer output')

    def scalar_node_inputs(self,sources):
        for _,line in sources:
            node,height = re.findall(rf'\bi32 noundef ({REG})(?=,|\))',line)
            yield node,height

    def scalar_sibling(self,node,height,tree,first,job,sha2):
        def operands(op,value,description):
            return self.expect(rf'{op} i32 ({REG}), ({REG})',self.defs[value],description).groups()

        left,sibling = operands('add',node,'cached scalar sibling-node offset')
        narrowed,masked = operands('shl',left,'cached scalar FORS tree shift')
        if sha2:
            if narrowed!=first:
                raise ValueError('cached scalar node uses a different tree than its destination')
        elif self.word=='i64':
            self.expect(rf'trunc(?: nuw)? i64 {re.escape(tree)} to i32',self.defs[narrowed],
                        'cached scalar SHAKE producer tree')
        elif narrowed!=tree:
            raise ValueError('cached i686 SHAKE node uses a different tree than its destination')
        scale = self.expect(rf'and i32 ({REG}), 31',self.defs[masked],'cached FORS tree shift mask')[1]
        depth,h = operands('sub',scale,'cached FORS tree depth minus height')
        if h!=height:
            raise ValueError('cached scalar tree shift uses the wrong node height')
        params,offset = self.field(depth,'i32')
        if offset!=(16 if self.word=='i32' else 28):
            raise ValueError('cached scalar FORS depth is read from the wrong parameter field')
        param_field = 9 if sha2 else 6 if self.packed_target else 7
        self.read_field(params,'ptr','%_1',param_field*self.pointer_bytes)
        shifted = self.expect(rf'xor i32 ({REG}), 1',self.defs[sibling],'cached FORS sibling bit')[1]
        digit,mask = operands('lshr',shifted,'cached FORS selected digit shift')
        self.expect(rf'and i32 {re.escape(height)}, 31',self.defs[mask],'cached FORS digit shift mask')
        if sha2:
            self.read_field(digit,'i32',job,8)
        else:
            address = self.load_address(digit,'i32')
            data = self.expect(rf'getelementptr inbounds nuw \[4 x i8\], ptr ({REG}), '
                               rf'{self.word} {re.escape(tree)}',self.defs[address],
                               'cached SHAKE digit for the destination tree')[1]
            digits,offset = self.field(data,'ptr')
            if offset!=self.pointer_bytes:
                raise ValueError('cached scalar SHAKE uses the wrong digit data field')
            self.read_field(digits,'ptr','%_1',(7 if self.packed_target else 6)*self.pointer_bytes)
            load_block,_ = self.location[digit]
            self.below(load_block,tree,digits)

    def scalar_destination(self,slot,block,family,sources):
        word = self.word
        word_bytes = self.pointer_bytes
        sha2 = family=='8sha2_ops'
        cell = self.expect(rf'getelementptr inbounds nuw \[{self.cell_width} x i8\], ptr ({REG}), {word} ({REG})',
                           self.defs[slot],'cached scalar cell address')
        vector,offset = self.field(cell[1],'ptr')
        if offset!=word_bytes:
            raise ValueError('cached scalar cell uses the wrong vector data field')
        capture,field = self.field(vector,'ptr')
        if capture!='%_1' or field not in (5*word_bytes,(7 if sha2 else 10)*word_bytes):
            raise ValueError('cached scalar write uses the wrong captured vector')
        self.below(block,cell[2],vector)
        index = cell[2]
        if self.defs[index].startswith(f'load {word},'):
            job,offset = self.field(index,word)
            if offset!=(12 if word_bytes==4 else 16):
                raise ValueError('cached scalar target is not the slot field of its ticket')
            _,xmss,level,_ = self.ticket(job)
            if field==5*word_bytes:
                self.through(block,xmss)
                self.scalar_producer(sources,'xmss')
            elif sha2:
                self.through(block,level)
                self.scalar_producer(sources,'node')
                for node,height in self.scalar_node_inputs(sources):
                    self.read_field(node,'i32',job,8)
                    self.read_field(height,'i32',job,4)
            else:
                raise ValueError('SHAKE group used a direct FORS cell index')
            return
        if field==5*word_bytes:
            raise ValueError('computed FORS row points into the XMSS vector')
        auth = re.fullmatch(rf'add nuw {word} ({REG}), ({REG})',self.defs[index])
        level = re.fullmatch(rf'add {word} ({REG}), ({REG})',self.defs[index])
        if auth:
            index = self.expect(rf'add nuw {word} ({REG}), 1',self.defs[auth[1]],
                                'cached scalar small column')[1]
        elif level:
            index = level[2]
        stride,tree = self.expect(rf'mul {word} ({REG}), ({REG})',self.defs[index],
                                  'cached scalar FORS row stride').groups()
        stride_ref,disp = self.field(stride,word)
        if disp!=0:
            raise ValueError('cached scalar FORS stride is displaced')
        self.read_field(stride_ref,'ptr','%_1',(8 if sha2 else 9)*word_bytes)
        first = tree
        if sha2 and word_bytes==8:
            first = self.expect(rf'zext i32 ({REG}) to i64',self.defs[tree],'cached SHA-2 FORS tree')[1]
        if not sha2:
            lane,first = self.expect(rf'add nuw {word} ({REG}), ({REG})',self.defs[tree],
                                     'cached SHAKE scalar first tree plus lane').groups()
        job,disp = self.field(first,'i32' if sha2 else word)
        if disp!=(4 if sha2 else word_bytes):
            raise ValueError('cached scalar tree is not selected from its job')
        _,_,level_arm,small_arm = self.ticket(job)
        self.through(block,level_arm if level else small_arm)
        if not sha2:
            self.scalar_loop(block,lane,job,word,8 if word_bytes==4 else 16)
        if auth:
            cutoff_byte = 12 if sha2 or word_bytes==4 else 4
            self.scalar_loop(block,auth[2],job,'i32',cutoff_byte)
            self.scalar_producer(sources,'node')
            for node,height in self.scalar_node_inputs(sources):
                if word_bytes==8:
                    self.expect(rf'trunc nuw i64 {re.escape(auth[2])} to i32',self.defs[height],
                                'cached scalar auth producer height')
                elif height!=auth[2]:
                    raise ValueError('cached scalar auth producer uses a different height')
                self.scalar_sibling(node,height,tree,first,job,sha2)
        elif level:
            if sha2:
                raise ValueError('direct SHA-2 job unexpectedly recomputes its slot')
            h = self.expect(rf'add(?: nuw nsw)? {word} ({REG}), 1',self.defs[level[1]],
                            'cached scalar FORS level column')[1]
            if word_bytes==8:
                h = self.expect(rf'zext i32 ({REG}) to i64',self.defs[h],'cached scalar FORS height')[1]
            self.read_field(h,'i32',job,12 if word_bytes==4 else 4)
            self.scalar_producer(sources,'node')
            for node,height in self.scalar_node_inputs(sources):
                if h!=height:
                    raise ValueError('cached scalar level producer uses a different height')
                self.scalar_sibling(node,height,tree,first,job,sha2)
        else:
            self.scalar_producer(sources,'secret')

    def copy_source(self,value,block,pos,family,slot):
        root,offset = self.pointer(value)
        size = self.allocation(root)
        if offset is None or offset<0 or offset%self.width or offset+self.width>size:
            raise ValueError('cached digest copy does not select a complete output lane')
        scalar = []
        for name,before,line in self.last_stores(root,offset,offset+self.width,block,pos):
            called = self.call_pointer(line)
            copy = COPY.fullmatch(line)
            if (called and self.pointer(called[1])==(root,0)
                    and re.search(rf'\bdereferenceable\({size}\)',called[2])
                    and any(f'{producer}Kj{self.width:x}_' in called[0] for producer in SCALAR_RESULTS+PACKED_RESULTS)):
                if ('9shake' in called[0])!=(family=='9shake_ops'):
                    raise ValueError('cached digest producer belongs to a different hash family')
                single = any(f'{producer}Kj{self.width:x}_' in called[0]
                             for producer in SCALAR_RESULTS)
                if single and size!=self.width or not single and size not in (3*self.width,8*self.width):
                    raise ValueError('cached producer output has the wrong number of lanes')
                if single:
                    scalar.append((called[0],line))
                else:
                    phase = ('level' if 'fors_group_level' in called[0]
                             else 'small' if 'fors_nodes' in called[0] else 'secret')
                    if 'fors_nodes' in called[0]:
                        last = re.search(rf'\bi32 noundef ({REG})\)$',line)
                        phase = ('small' if last and self.defs.get(last[1],'').startswith('trunc nuw i64 ')
                                 else 'level')
                    self.lane_destination(slot,block,root,offset//self.width,size//self.width,phase,(name,before,line))
            elif (family=='9shake_ops' and copy and size==int(copy[4])==self.width
                  and self.pointer(copy[2])==(root,0)):
                # The scalar SHAKE secret uses a separate squeeze buffer.
                self.squeeze_loop(copy[3],name,before)
            else:
                raise ValueError(f'unrecognized producer of cached digest bytes: {line}')
        return scalar

    def squeeze_loop(self,source,block,before):
        root,offset = self.pointer(source)
        if offset!=0 or self.allocation(root)!=self.width or self.width not in (24,32):
            raise ValueError('cached SHAKE squeeze uses the wrong destination extent')
        (loop,store_index,store), = self.last_stores(root,0,self.width,block,before)
        store = self.expect(STORE,store,'SHAKE squeeze byte store')
        dest = self.expect(rf'getelementptr inbounds nuw i8, ptr {re.escape(root)}, {self.word} ({REG})',
                           self.defs[store[3]],'SHAKE squeeze output cursor')
        if store[1]!='i8':
            raise ValueError('cached SHAKE squeeze does not store one byte per iteration')
        pred,done,header = self.branch(loop)
        count = self.expect(rf'icmp eq {self.word} ({REG}), {self.width}',self.defs[pred],'SHAKE squeeze length')[1]
        self.increment(count,dest[1])
        initial = self.loop_entry(dest[1],count,loop)
        if done!=block or self.parents[done]!={loop} or self.parents[header]!={loop,initial}:
            raise ValueError('cached SHAKE squeeze does not enter and reach the copy through its byte loop')

        byte = self.expect(rf'trunc i64 ({REG}) to i8',self.defs[store[2]],'SHAKE squeeze byte')
        shift = self.expect(rf'lshr i64 ({REG}), ({REG})',self.defs[byte[1]],'SHAKE squeeze extraction')
        bit_shift = shift[2]
        if self.word=='i32':
            bit_shift = self.expect(rf'zext nneg i32 ({REG}) to i64',self.defs[bit_shift],
                                    'i686 SHAKE squeeze shift extension')[1]
        mask = self.expect(rf'and {self.word} ({REG}), 56',self.defs[bit_shift],'SHAKE squeeze shift mask')
        pos = self.expect(rf'shl nuw nsw {self.word} ({REG}), 3',self.defs[mask[1]],'SHAKE squeeze shift scale')[1]
        load = self.expect(rf'load i64, ptr ({REG}), align (?:4|8)',self.defs[shift[1]],'SHAKE squeeze state load')[1]
        indexed = self.expect(rf'getelementptr inbounds nuw \[8 x i8\], ptr ({REG}), {self.word} ({REG})',
                              self.defs[load],'SHAKE squeeze state lane')
        state,lane = indexed.groups()
        if self.allocation(state)!=(204 if self.word=='i32' else 208):
            raise ValueError('cached SHAKE squeeze does not read its scalar sponge')

        test,refresh,ordinary = self.branch(header)
        cursor = self.expect(rf'icmp eq {self.word} ({REG}), 136',self.defs[test],'SHAKE squeeze rate test')[1]
        if self.parents[loop]!={ordinary,refresh} or self.parents[ordinary]!={header} or self.parents[refresh]!={header}:
            raise ValueError('cached SHAKE squeeze changes its loop-entry branches')
        if self.phi(pos)!={ordinary:cursor,refresh:'0'}:
            raise ValueError('cached SHAKE squeeze reads a different position than the rate test')
        lanes = self.phi(lane)
        self.expect(rf'lshr {self.word} {re.escape(cursor)}, 3',self.defs[lanes[ordinary]],'SHAKE squeeze word index')
        if lanes!={ordinary:lanes[ordinary],refresh:'0'}:
            raise ValueError('cached SHAKE squeeze does not reload its selected word')
        progress = self.phi(cursor)
        self.increment(progress[loop],pos)
        if self.loop_entry(cursor,progress[loop],loop)!=initial:
            raise ValueError('cached SHAKE squeeze input and output cursors start differently')
        bounded,read,_ = self.branch(ordinary)
        self.expect(rf'icmp ult {self.word} {re.escape(cursor)}, 200',self.defs[bounded],'SHAKE squeeze state bound')
        if read!=loop or self.blocks[refresh][-1]!=f'br label %{loop}':
            raise ValueError('cached SHAKE squeeze does not return from its rate branch to the byte loop')
        writes = [(name,i) for name in (header,ordinary,refresh,loop)
                  for i,line in enumerate(self.blocks[name]) if self.write_to(line,root) is not None]
        if writes!=[(loop,store_index)]:
            raise ValueError('cached SHAKE squeeze has an additional write to its output')
        self.state_producer(state,0,200,initial,len(self.blocks[initial]),SCALAR_PERMUTE)

    @staticmethod
    def expect(pattern,text,description):
        match = re.fullmatch(pattern,text)
        if not match:
            raise ValueError(f'unrecognized {description}: {text}')
        return match

    def phi(self,value):
        form = self.expect(rf'phi {self.word} (.*)',self.defs[value],'LLVM loop phi')
        arms = [self.expect(rf'\[ ({REG}|0), %([\w.-]+) \]',arm,'LLVM loop phi arm')
                for arm in re.split(r'(?<=\]), (?=\[ )',form[1])]
        if len(arms)!=2 or arms[0][2]==arms[1][2]:
            raise ValueError('cached LLVM byte loop must have two distinct phi predecessors')
        return {arm[2]:arm[1] for arm in arms}

    def branch(self,block):
        return self.expect(rf'br i1 ({REG}), label %([\w.-]+), label %([\w.-]+)',
                           self.blocks[block][-1],'LLVM conditional branch').groups()

    def increment(self,value,previous):
        self.expect(rf'add nuw nsw {self.word} {re.escape(previous)}, 1',
                    self.defs[value],'LLVM byte cursor increment')

    def loop_entry(self,cursor,next_value,loop):
        incoming = self.phi(cursor)
        initial, = [name for name in incoming if name!=loop]
        if incoming!={loop:next_value,initial:'0'}:
            raise ValueError('cached LLVM byte cursor does not run from zero')
        return initial

    def load(self,value,kind):
        return self.pointer(self.load_address(value,kind))

    def load_address(self,value,kind):
        load = re.fullmatch(rf'load {kind}, ptr ({REG}), align \d+',self.defs.get(value,''))
        if not load:
            raise ValueError(f'cached digest word is not read from its state: {value}')
        return load[1]

    def from_state(self,value,kind,root,offset,layout,producer):
        actual,at = self.load(value,kind)
        if actual!=root or at!=offset or self.allocation(root)!=layout:
            raise ValueError('cached digest reads the wrong state word')
        block,before = self.location[value]
        return self.state_producer(root,at,at+type_size(kind),block,before,producer)

    def state_producer(self,root,start,end,block,before,producer):
        origins = self.last_stores(root,start,end,block,before)
        for _,_,line in origins:
            called = self.call_pointer(line)
            if (not called or not any(name in called[0] for name in producer) or self.pointer(called[1])!=(root,0)
                    or not re.search(rf'\bdereferenceable\({self.allocation(root)}\)',called[2])):
                raise ValueError(f'cached digest reads a state without the expected producer: {line}')
        return origins

    def byte_stores(self,writes,family):
        # Byte-at-a-time lowering serializes the numeric word, independent of target byte order.
        kind,size,big = ('i32',4,True) if family=='8sha2_ops' else ('i64',8,False)
        parts = []
        for dst,_,byte,_ in sorted(writes):
            trunc = re.fullmatch(rf'trunc(?: nuw)? {kind} ({REG}) to i8',self.defs.get(byte,''))
            if not trunc:
                raise ValueError('cached digest byte is not a truncation of its source word')
            shift = re.fullmatch(rf'lshr {kind} ({REG}), (\d+)',self.defs.get(trunc[1],''))
            word,bits = (shift[1],int(shift[2])) if shift else (trunc[1],0)
            expected = ((size-1-dst%size) if big else dst%size)*8
            if bits!=expected:
                raise ValueError('cached digest byte has the wrong shift or byte order')
            parts.append(word)
        root,_ = self.load(parts[0],kind)
        for dst in range(0,len(parts),size):
            if len(set(parts[dst:dst+size]))!=1:
                raise ValueError('cached digest byte group uses several source words')
            layout = 32 if big else 204 if self.word=='i32' else 208
            self.from_state(parts[dst],kind,root,dst,layout,
                            ('6sha2566stream9remainder',) if big else SCALAR_PERMUTE)

    def packed_words(self,writes,slot,block):
        if not self.little:
            raise ValueError('cached packed SHAKE output requires little-endian word stores')
        writes = sorted(writes)
        root,at = self.load(writes[0][2],'i64')
        size = self.allocation(root)
        if size not in (25*24,25*64) or at is None or at%8 or not 0<=at<size//25:
            raise ValueError('cached packed SHAKE output has an invalid starting lane')
        permutes = self.from_state(writes[0][2],'i64',root,at,size,PACKED_PERMUTE)
        for offset,_,word,_ in writes[1:]:
            if self.from_state(word,'i64',root,at+offset//8*(size//25),size,PACKED_PERMUTE)!=permutes:
                raise ValueError('cached packed digest words have different permutation producers')
        self.lane_destination(slot,block,root,at//8,size//200,'secret',permutes=permutes)

    def arm_sha2(self,writes):
        seed_roots = set()
        for offset,kind,value,_ in sorted(writes):
            count = type_size(kind)
            expected = ', '.join(f'i32 {(i//4)*4+3-i%4}' for i in range(count))
            shuffle = re.fullmatch(rf'shufflevector <16 x i8> ({REG}), <16 x i8> poison, <{count} x i32> <{expected}>',
                                   self.defs.get(value,''))
            cast = re.fullmatch(rf'bitcast <4 x i32> ({REG}) to <16 x i8>',self.defs.get(shuffle[1],'') if shuffle else '')
            add = re.fullmatch(rf'add <4 x i32> ({REG}), ({REG})',self.defs.get(cast[1],'') if cast else '')
            if not add or offset not in (0,16) or not self.little:
                raise ValueError('cached Arm SHA-256 vector does not serialize its state group')
            intrinsic = 'sha256h' if offset==0 else 'sha256h2'
            if not self.defs.get(add[1],'').startswith(f'call <4 x i32> @llvm.aarch64.crypto.{intrinsic}('):
                raise ValueError('cached Arm SHA-256 uses the wrong compression half')
            seed,at = self.load(add[2],r'<4 x i32>')
            if at!=64+offset:
                raise ValueError('cached Arm SHA-256 adds the wrong seeded state words')
            seed_roots.add(seed)
        if len(seed_roots)!=1:
            raise ValueError('cached Arm SHA-256 uses multiple seeded states')

    def check(self,option,block,entry,family,setter,slot):
        packed_before = sum(map(len,self.group_lanes.values()))
        scalar = []
        root,offset = self.pointer(option)
        if offset!=0 or self.allocation(root)!=self.width+1:
            raise ValueError('cached digest option is not the expected owned layout')
        writes = []
        used = False
        for pos,line in enumerate(self.blocks[block]):
            move,put = COPY.fullmatch(line),STORE.fullmatch(line)
            if not (move or put):
                if self.write_to(line,root) is not None:
                    if not used and line.startswith('call void @llvm.lifetime.start.p0('):
                        continue
                    raise ValueError(f'cached option preparation contains an unsupported write: {line}')
                continue
            base,at = self.pointer(move[2] if move else put[3])
            if base!=root:
                continue
            used = True
            if at==0 and put and put.groups()[:2]==('i8','1'):
                continue
            kind = 'copy' if move else put[1]
            size = int(move[4]) if move else type_size(kind)
            if at is None or at<1 or at+size>self.width+1:
                raise ValueError('cached digest store leaves the option payload')
            writes.append((at-1,kind,move[3] if move else put[2],pos))
        covered = [byte for at,kind,_,_ in writes for byte in
                   range(at,at+(self.width if kind=='copy' else type_size(kind)))]
        if sorted(covered)!=list(range(self.width)):
            raise ValueError('cached LLVM digest bytes are not written exactly once')
        kinds = {kind for _,kind,_,_ in writes}
        if kinds=={'copy'}:
            [(at,_,source,pos)] = writes
            move = COPY.fullmatch(self.blocks[block][pos])
            if at!=0 or int(move[4])!=self.width or move[1]!=self.word:
                raise ValueError('cached digest copy uses an incorrect source width')
            scalar = self.copy_source(source,block,pos,family,slot)
        elif kinds=={'i8'}:
            self.byte_stores(writes,family)
        elif kinds=={'i64'} and family=='9shake_ops':
            self.packed_words(writes,slot,block)
        elif kinds in ({'<16 x i8>'},{'<16 x i8>','<8 x i8>'}) and family=='8sha2_ops':
            self.arm_sha2(writes)
        else:
            raise ValueError('cached LLVM digest stores have no checked source layout')
        if sum(map(len,self.group_lanes.values()))==packed_before:
            self.scalar_destination(slot,block,family,scalar)
        for line in self.blocks[entry]:
            if f'@{setter}(' in line:
                break
            if self.write_to(line,root) is not None:
                raise ValueError('cached option changes between its preparation and initializer call')


def type_size(kind):
    if kind.startswith('i'):
        return int(kind[1:])//8
    lanes, bits = re.fullmatch(r'<(\d+) x i(\d+)>',kind).groups()
    return int(lanes)*int(bits)//8
