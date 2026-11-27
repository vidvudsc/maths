"""Independent standard-library coefficient count for the twin-hub trees."""
from math import comb

def add_branches(counts, branches, leaves, offset, factor):
    # Expand ((1+x)^7+x)^branches (1+x)^leaves x^offset.
    for j in range(branches+1):
        power = leaves+7*(branches-j)
        coefficient = factor*comb(branches,j)
        for k in range(power+1):
            counts[offset+j+k] += coefficient
            coefficient = coefficient*(power-k)//(k+1)

def modes(counts):
    peak = max(counts)
    return [i for i,x in enumerate(counts) if x==peak]

if __name__=='__main__':
    common=[0]*2883
    add_branches(common,360,0,0,1)
    before,after=common.copy(),common.copy()
    add_branches(before,180,1260,1,2)
    add_branches(after,0,2520,1,1)
    assert before[1]==2882 and after[1]==2881
    assert modes(before)==[1255] and modes(after)==[1253]
    print('Direct binomial expansion: unique peaks 1255 and 1253.')
