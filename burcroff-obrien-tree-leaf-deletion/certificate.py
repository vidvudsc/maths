"""Exact evaluations at one of the two tree domination polynomials."""


def product(left,right):
    f,df=left
    g,dg=right
    return f*g,df*g+f*dg


def power(pair,n):
    f,df=pair
    return f**n,n*df*f**(n-1)


def add(*terms):
    return tuple(map(sum,zip(*terms)))


def subtract(left,right):
    return tuple(a-b for a,b in zip(left,right))


def tree_counts(k,t):
    x=(1,1)
    leaves=power((2,1),k)
    child_selected=product(x,leaves)
    child_absent=power(x,k)
    child=add(child_selected,child_absent)
    branch_selected=product(x,child)
    branch_dominated=child_selected
    branch_undominated=child_absent
    valid=add(branch_selected,branch_dominated)
    all_states=add(valid,branch_undominated)
    selected=product(x,power(all_states,t))
    absent=subtract(power(valid,t),power(branch_dominated,t))
    old=add(selected,absent)
    new=add(product((2,1),selected),product(x,power(valid,t)))
    return old,new


def main():
    from direct_witness import mode,witness_rows
    for row,(order,peak) in zip(witness_rows(),((11398,6227),(11399,6229))):
        assert len(row)==order+1 and mode(row)==(peak,peak)
        print(order,'vertices; every rank checked; unique mode',peak)


if __name__=='__main__':
    main()
