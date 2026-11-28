"""Independent rooted-path transfers at the boundaries of the three certificates."""
from verify import counts, modes, smaller
from central_window import window


def add(a,b):
    n=max(len(a),len(b))
    return [x+y for x,y in zip(a+[0]*(n-len(a)),b+[0]*(n-len(b)))]


def multiply(a,b):
    out=[0]*(len(a)+len(b)-1)
    for j,v in enumerate(b):
        if v:
            for i,w in enumerate(a):
                out[i+j]+=w*v
    return out


def root(children):
    selected=[0,1]
    valid=uncovered=[1]
    for s,d,u in children:
        local=add(s,d)
        selected=multiply(selected,add(local,u))
        valid=multiply(valid,local)
        uncovered=multiply(uncovered,d)
    return selected,add(valid,[-v for v in uncovered]),uncovered


def check():
    paths=[root([])]
    for _ in range(2):paths.append(root([paths[-1]]))
    cache={}
    def audit(a,b,c):
        if (a,b,c) not in cache:
            active,covered,_=root([paths[0]]*a+[paths[1]]*b+[paths[2]]*c)
            row=add(active,covered)
            assert row==counts(a,b,c)
            lo,hi=modes(row[::-1])
            if a+c>=80:
                left,right=window(a+c,b+c)
                assert left<=lo<=hi<=right
            cache[a,b,c]=lo,hi
        return cache[a,b,c]
    cases=[(0,0,80),(1,0,79),(0,398,1),(0,399,1),(0,405,80),
           (201,0,0),(0,0,200),(396,0,2),(397,0,2),(400,0,0),
           (80,320,0),(81,319,0),(10,293,70),(2,398,0),(0,603,120)]
    for a,b,c in cases:
        lo,hi=audit(a,b,c)
        for triple in smaller(a,b,c):
            ml,mh=audit(*triple)
            assert max(lo-mh-2,ml-hi)<=0
    print(len(cache),'full coefficient rows matched independent rooted-path transfers')


if __name__=='__main__':
    check()
