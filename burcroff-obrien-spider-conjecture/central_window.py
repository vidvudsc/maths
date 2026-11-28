"""Exact rational constants and the finite part of the mode-window certificate."""
from fractions import Fraction as F
from math import ceil, comb, factorial, floor

from unimodality import binomial_step


def window(a,b):
    mean=F(a,2)+F(2*b,3)
    variance=F(a,4)+F(2*b,9)
    bias=F(b,27)/variance
    return ceil(mean+bias-F(11,20)),floor(mean+bias+F(11,20))


def inequalities():
    # Bounds for replacing the Fourier integrand on 0 <= theta <= 3/4.
    d=F(5,4)
    sine=(3*d+1)/24
    cubic=(3*d**3+45*d*d/15+315*d/225+F(945,3375))/6
    phase=15*F(9,1000)
    modulus=(15*d+F(105,18))/30
    variance=F(800,9)
    assert (sine+cubic+phase+modulus)/variance+F(1,1000)<F(39,1000)
    cutoff=F(3,4)
    assert F(1,24)-F(1,18)*(1-cutoff**2/12)**2<0
    assert -F(1,24)+cutoff**2/720+F(1,16)/(1-cutoff**2/4)<F(1,30)
    assert F(2,9)/(1-F(2,9)*cutoff**2)/30<F(9,1000)
    assert F(1,18)/(1-F(2,9)*cutoff**2)<F(1,15)
    def exp_lower(x):
        return sum(x**j/factorial(j) for j in range(40))
    assert 6*90**2/exp_lower(variance/4)+6/exp_lower(9*variance/64)<F(1,1000)
    # Perturbations from an absent center and from failing to cover it.
    s=80
    ratio=F(5,6)**s
    assert 40*(F(s,2)+F(25,4))*ratio<F(1,500)
    assert 3*(F(2*s,3))**2*ratio<F(1,250)
    assert (F(s+1,s))**2*F(5,6)<1
    assert 3*400**2*F(1,3)**200<F(1,1000)
    # Check bounding shifts when at most one Bernoulli of each kind changes.
    assert (F(1,4)+F(2,9))/(6*F(160,9))<F(1,100)


def finite(maximum=399):
    tol=F(5,6)**80+F(1,3)**80
    tests=0
    powers=[1]
    for b in range(maximum+1):
        row=powers
        for a in range(maximum+1-b):
            m=a+b
            if m>=80:
                lo,hi=window(a,b)
                mass=2**a*3**b
                margin=min(row[lo]-row[lo-1],row[hi]-row[hi+1])
                assert margin*tol.denominator>mass*tol.numerator,(a,b,lo,hi)
                tests+=1
            row=binomial_step(row,1,1)
        powers=binomial_step(powers,1,2)
    return tests


if __name__=='__main__':
    inequalities()
    print(finite(),'center polynomials passed both strict mode-window bounds')
