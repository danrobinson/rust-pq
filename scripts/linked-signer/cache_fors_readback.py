"""Check SHAKE FORS slot values against the original public signing inputs."""
from wots_chains import agrees,c,padded,require


def lane_input(env,state,value):
    bindings = env.packed_lanes.definitions
    names = value.variables & bindings.keys()
    require(len(names)==1,'FORS block does not identify a single permutation')
    lane,preimage = bindings[next(iter(names))]
    agrees(state,value,lane.get_bytes(0,env.n),'FORS block is not the SHAKE output prefix')
    return preimage


def check_public_forest(env,state,geometry,digest,secret,seed,rows):
    """Identify each observed hash request and its recursive call operands from the public input."""
    h,_,hp,a,k = geometry
    require(all(not (clause.variables & env.fors_child_calls.keys()) for clause in state.solver.constraints),
            'public FORS readback restricted a recursive result')
    n = env.n
    md = (a*k+7)//8
    tree_size = (h-hp+7)//8
    tree = digest.get_bytes(md,tree_size)[h-hp-1:0].zero_extend(64-h+hp)
    keypair = digest.get_bytes(md+tree_size,(hp+7)//8)[hp-1:0].zero_extend(32-hp)
    prefix = c.Concat(c.BVV(0,64),tree)
    def address(kind,index,height=0):
        return c.Concat(prefix,c.BVV(kind,32),keypair,c.BVV(height,32),index)
    def check_secret(value,index):
        agrees(state,lane_input(env,state,value),padded(c.Concat(seed,address(6,index),secret)),
               'public FORS secret differs from FIPS PRF input')
    require(len(rows)==k*(a+1),'incomplete public FORS rows')
    bits = digest.size()
    for i in range(k):
        digit = digest[bits-1-a*i:bits-a*(i+1)].zero_extend(32-a)
        index = (i<<a)+digit
        start = i*(a+1)
        check_secret(rows[start].digest,index)
        sibling = index^1
        leaf_input = lane_input(env,state,rows[start+1].digest)
        child_secret = leaf_input.get_bytes(n+32,n)
        check_secret(child_secret,sibling)
        agrees(state,leaf_input,padded(c.Concat(seed,address(3,sibling),child_secret)),
               'public FORS sibling leaf differs from FIPS F input')
        for height in range(1,a):
            sibling = c.LShR(index,height)^1
            parent = lane_input(env,state,rows[start+1+height].digest)
            children = []
            for side in (0,1):
                child = parent.get_bytes(n+32+side*n,n)
                names = child.variables & env.fors_child_calls.keys()
                require(len(names)==1,'FORS parent lacks its recursive child call')
                result,sk,pk,addr,idx,level = env.fors_child_calls[next(iter(names))]
                agrees(state,child,result,'FORS parent used a different child result')
                agrees(state,c.And(sk==secret,pk==seed,addr==c.Concat(
                    tree.reversed,c.BVV(0,32),c.BVV(3,32).reversed,keypair.reversed),
                    idx==2*sibling+side,level==height-1),True,'public FORS child differs from FIPS call')
                children.append(child)
            agrees(state,parent,padded(c.Concat(seed,address(3,sibling,height),*children)),
                   'public FORS sibling differs from FIPS parent input')
