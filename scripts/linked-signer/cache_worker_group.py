"""Specify the batched FORS requests and publication sequence of one SHAKE ticket."""
from cache_fors_producers import check as check_forest
from wots_chains import STACK,agrees,blob,c,integer,load,put,require,return_call


class PackedGroup:
    def __init__(self,env,geometry,active,small,first,*,height=None,digits=None):
        self.env,self.n = env,env.n
        self.a,self.k = geometry
        self.active,self.small,self.first = active,small,first
        self.cutoff = min(self.a,7)
        self.height = blob('group_node_height',4) if height is None else height
        self.digits = blob('indices_pointer',8) if digits is None else digits
        self.stages = ([None,*range(self.cutoff)] if small else [self.height.zero_extend(32)])
        self.values = [[blob('batched_node',self.n) for _ in range(8)] for _ in self.stages]
        suffix = f'Kj{self.n:x}_EB8_'.encode()
        self.secrets,self.level = [env.fun(stem+suffix,b'5cache9shake_ops')[0] for stem in
                                   (b'18fors_group_secrets',b'16fors_group_level')]
        self.row = c.Concat(c.BVV(2 if small else 1,32).reversed,
                            c.BVV(self.cutoff,32).reversed if small else self.height.reversed,
                            first.reversed,c.BVV(active,64).reversed)

    def start(self,s,indices):
        s.add_constraints(c.ULE(self.first,self.k-self.active))
        if not self.small:
            s.add_constraints(c.UGE(self.height,self.cutoff),c.ULT(self.height,self.a))
        put(s,indices+8,self.digits,8)
        put(s,indices+16,self.k,8)

    def location(self,ordinal):
        stage,lane = divmod(ordinal,self.active)
        h = self.stages[stage]
        column = 0 if h is None else h+1
        return (self.first+lane)*(self.a+1)+column

    def produce(self,t,ordinal,params,sk,seed,addr):
        stage,lane = divmod(ordinal,self.active)
        require(lane==0 and stage<len(self.stages),'FORS batch call order')
        h = self.stages[stage]
        require(t.addr==(self.secrets if h is None else self.level),'wrong grouped FORS producer')
        for j,v in enumerate((params,self.digits,self.k,self.first,self.active)):
            agrees(t,getattr(t.regs,f'x{j}'),v,'grouped FORS slice or geometry')
        if h is None:
            address_ptr = t.regs.x7
            agrees(t,t.regs.x5,sk,'grouped FORS secret seed')
            agrees(t,t.regs.x6,seed,'grouped FORS public seed')
        else:
            agrees(t,t.regs.x5,h,'grouped FORS node height')
            agrees(t,t.regs.x6,sk,'grouped FORS secret seed')
            agrees(t,t.regs.x7,seed,'grouped FORS public seed')
            address_ptr = load(t,t.regs.sp,8).reversed
        agrees(t,load(t,address_ptr,32),addr,'grouped FORS tree address')
        out = integer(t,t.regs.x8)
        require(integer(t,t.regs.sp)<=out<=STACK-8*self.n,'group output outside frame')
        if t.globals.get('solo_execution',False):
            mode = 'group_secret' if h is None else 'group_level'
            returned,value = check_forest(self.env,self.env.zero,self.a,self.k,mode,integer(t,self.first),state=t)
            self.values[stage] = value.chop(8*self.n)
            return returned
        t.memory.store(out,c.Concat(*self.values[stage]),size=8*self.n,endness='Iend_BE')
        return_call(t)
        return t

    def events(self):
        return tuple(event for _ in self.stages for event in ('batch',*('acquire','publish')*self.active))

    def value(self,ordinal):
        stage,lane = divmod(ordinal,self.active)
        return self.values[stage][lane]
