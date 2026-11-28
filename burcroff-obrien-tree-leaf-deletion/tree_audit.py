"""Independent exact tree DP in a packed integer, using the system GMP library."""
from collections import Counter
from ctypes import (CDLL, POINTER, Structure, byref, c_int, c_size_t, c_ulong,
                    c_void_p, create_string_buffer)
from ctypes.util import find_library

from direct_witness import witness_rows


class Raw(Structure):
    _fields_=[('allocated',c_int),('used',c_int),('limbs',POINTER(c_ulong))]


lib=CDLL(find_library('gmp') or 'libgmp.so')
ptr=POINTER(Raw)


def binding(name,args,result=None):
    f=getattr(lib,'__gmpz_'+name)
    f.argtypes=args
    f.restype=result
    return f


init=binding('init_set_ui',[ptr,c_ulong])
clear=binding('clear',[ptr])
add=binding('add',[ptr,ptr,ptr])
sub=binding('sub',[ptr,ptr,ptr])
mul=binding('mul',[ptr,ptr,ptr])
power=binding('pow_ui',[ptr,ptr,c_ulong])
shift=binding('mul_2exp',[ptr,ptr,c_ulong])
export=binding('export',[c_void_p,POINTER(c_size_t),c_int,c_size_t,c_int,c_size_t,ptr],c_void_p)
sizeinbase=binding('sizeinbase',[ptr,c_int],c_size_t)


class Integer:
    def __init__(self,value=0):
        self.raw=Raw()
        init(byref(self.raw),value)

    def __del__(self):
        clear(byref(self.raw))

    def operation(self,fn,other):
        result=Integer()
        fn(byref(result.raw),byref(self.raw),byref(other.raw))
        return result

    def __add__(self,other):return self.operation(add,other)
    def __sub__(self,other):return self.operation(sub,other)
    def __mul__(self,other):return self.operation(mul,other)

    def __pow__(self,n):
        result=Integer()
        power(byref(result.raw),byref(self.raw),n)
        return result


def tree(with_leaf):
    parents=[-1]
    def attach(parent):
        parents.append(parent)
        return len(parents)-1
    for i in range(1024):
        arm=attach(0)
        support=attach(arm)
        for _ in range(9):attach(support)
        if i==0:
            for _ in range(19):
                extra=attach(support)
                for _ in range(6):attach(extra)
    if with_leaf:attach(0)
    return parents


def verify_packed(parents,row):
    n=len(parents)
    width=(n+8)//8
    x=Integer(1)
    shift(byref(x.raw),byref(x.raw),8*width)
    # Identify identical rooted subtrees directly from the supplied edges.
    children=[[] for _ in parents]
    for child,parent in enumerate(parents[1:],1):
        assert parent<child
        children[parent].append(child)
    ids=[0]*n
    shapes={}
    states=[]
    for i in reversed(range(n)):
        key=tuple(sorted(Counter(ids[j] for j in children[i]).items()))
        if key not in shapes:
            active=x
            valid=absent=Integer(1)
            for child,multiplicity in key:
                selected,dominated,requires_parent=states[child]
                active=active*(selected+dominated+requires_parent)**multiplicity
                valid=valid*(selected+dominated)**multiplicity
                absent=absent*dominated**multiplicity
            shapes[key]=len(states)
            states.append((active,valid-absent,absent))
        ids[i]=shapes[key]
    selected,dominated,_=states[ids[0]]
    result=selected+dominated
    assert len(row)==n+1 and sizeinbase(byref(result.raw),2)<=8*width*len(row)
    buffer=create_string_buffer(width*len(row))
    written=c_size_t()
    export(buffer,byref(written),-1,1,0,0,byref(result.raw))
    packed=memoryview(buffer).cast('B')
    for j,c in enumerate(row):
        assert int.from_bytes(packed[j*width:(j+1)*width],'little')==c,(n,j)


if __name__=='__main__':
    for has_leaf,row in enumerate(witness_rows()):
        verify_packed(tree(has_leaf),row)
        print('Independent tree recurrence matched all',len(row),'coefficients',flush=True)
