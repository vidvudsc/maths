# Four identities for Kurkov’s extended Stirling numbers

Mikhail Kurkov’s triangle begins with the rows $(1,1)$, $(2,3,1)$, $(4,5,1)$ and $(6,11,6,1)$. In 2022 he proposed four identities relating these rows to two other sequences. The argument below gives all four from one count of weakly increasing integer tuples. It also gives a formula for the sum of rows with any fixed binary weight. [Kurkov’s statement and defining program](https://oeis.org/A358631) · [A347205](https://oeis.org/A347205) · [A052852](https://oeis.org/A052852)

Write $h$ for the number of ones in the binary expansion of $k$, $A$ for A347205, and $F_k(z)=\sum_{i=1}^{h+2}T(k,i)z^{i-1}$ for the row polynomial. The four claims are

1. $T(k,1)=(h+1)!\,A(k)$.
2. The alternating sum of every row vanishes.
3. $\sum_{k<2^n}F_k(1)=2\,\mathrm{A052852}(n+1)$, starting at $k=0$.
4. $F_k(m)=(h+1)!\,A(2^m(2k+1))$ for every nonnegative integer $m$.

## Count for a single row

Let the set bits of $k$ be $e_1<\cdots<e_h$, numbered from position zero. Put $s_0=0$ and $s_i=e_i-i+1$ for $1\le i\le h$. Define $W_k(m)$ as the number of integer tuples satisfying
$$
0\le t_0\le \cdots\le t_h,\qquad t_i\le m+s_i.
$$
When $k=0$, this is $m+1$.

These tuples compute $A(2^m(2k+1))$. For $k>0$ write $k=2^e(2q+1)$. Fix $t_0$, subtract it from all remaining coordinates, and set $j=m-t_0$. The remaining upper bounds are those for $q$ at parameter $e+j$. Hence
$$W_k(m)=\sum_{j=0}^m W_q(e+j).$$
To check the same recurrence for $A$, put $V_k(m)=A(2^m(2k+1))$. The defining equations are $A(0)=1$, $A(2x+1)=A(x)$ and $A(2x)=A(x)+A(x-2^{v_2(x)})$ for $x>0$. They give $V_0(m)=m+1$, $V_k(0)=V_q(e)$ and $V_k(m)-V_k(m-1)=V_q(e+m)$ for $m\ge1$. Induction on $k$ gives $V_k=W_k$.

## Recover the triangle

For $k>0$ let $u=k-2^{e_h}$, and let $g$ be the distance from $e_h$ to the preceding set bit, taking that preceding position to be $-1$ if $u=0$. Let $b(u)$ fill the highest missing bit below the leading bit of $u$, leaving $u$ unchanged if no such bit exists. Include $u=0$ in the unchanged case. These are the two operations in Kurkov’s recurrence. In his PARI formula the lower bits of $3\cdot2^{\lfloor\log_2 u\rfloor}-u-1$ are the complement of the lower bits of $u$, which explains the formula for $b$.

Reversing the column order in the recurrence for $P$ gives $F_0=1+z$ and
$$
F_k=(h+1)gF_u+
\begin{cases}
 F_{b(u)} & b(u)\ne u,\\
 z F_u & b(u)=u.
\end{cases}
$$
For the first summand the index of $P$ decreases by one and the weight decreases by one, so the power of $z$ stays fixed. In the second summand the index stays fixed. Its row has weight $h$ if a bit is filled and weight $h-1$ otherwise, giving the displayed shift. The leading term agrees because $P(k,1)=1$. Coefficients beyond each declared row are zero by induction in the recurrence for $P$ at indices exceeding the row length.

The same recurrence holds at $z=m$ for $(h+1)!\,W_k(m)$. Appending the highest bit to $u$ appends one coordinate whose bound exceeds the preceding bound $L$ by $g-1$. Each tuple for $u$ with final coordinate $t$ therefore has $g+(L-t)$ extensions.

If $b(u)\ne u$, the last $\ell\ge1$ upper bounds for $u$ all equal $L$, coming from the highest consecutive block of ones. Each preceding bound is at most $L-1$. Filling the bit immediately below that block replaces its $\ell$ bounds at $L$ by $\ell+1$ bounds at $L-1$. For a fixed prefix, the excess $L-t$ counts an additional coordinate $v$ with $t<v\le L$. The correspondence
$$
(t_1,\ldots,t_\ell,v)\longmapsto(t_1,\ldots,t_\ell,v-1)
$$
is a bijection from those endings to weakly increasing endings of length $\ell+1$ bounded by $L-1$. Thus $W_k=gW_u+W_{b(u)}$. Since $u$ has weight $h-1$ and $b(u)$ has weight $h$, multiplying by $(h+1)!$ gives the required recurrence.

If $b(u)=u$, every one of the $h$ bounds for $u$ equals $m$. Stars and bars gives $W_u(m)=\binom{m+h}{h}$. The same correspondence counts the excess as $\binom{m+h}{h+1}$. Multiplying that term by $h+1$ gives $m\binom{m+h}{h}$. This is exactly the $mF_u$ term after factorial normalization. The argument includes $m=0$ and $u=0$.

Both recursive indices are less than $k$. Induction now proves identity 4 for every $k,m$. Setting $m=0$ and using $A(2k+1)=A(k)$ gives identity 1. The row recurrence and $F_0=1+z$ show by induction that $1+z$ divides every $F_k$, giving identity 2.

## Sum over a fixed binary weight

In the rows $0\le k<2^n$ of weight $h$, the values $s_1,\ldots,s_h$ run over all weakly increasing $h$-tuples in $[0,n-h]$. We will show
$$
\sum_{\substack{k<2^n\\\mathrm{wt}(k)=h}} W_k(m)
=\frac{m+1}{h+1}\binom nh\binom{n+m+1}h.
$$

Fix $t_0$ and set $r=m-t_0$. Set $X_i=s_i+i$ and $Y_i=t_i-t_0+i$ for $1\le i\le h$. Now $X$ is an $h$-subset of $[1,n]$, $Y$ is an $h$-subset of $[1,n+r]$, and $Y_i\le X_i+r$. Reflecting $X$ in its interval and $Y$ in its own interval, then reversing the indices, changes this condition into $X'_i\le Y'_i$.

There are $\binom nh\binom{n+r}h$ unrestricted pairs. In a violating pair, take the first prefix where $Y'$ contains one more point than $X'$. That prefix ends by $n$ because all $h$ points of $X'$ have then appeared. Exchange the memberships of the two subsets throughout this prefix. This yields any $(h+1)$-subset of $[1,n]$ paired with an $(h-1)$-subset of $[1,n+r]$, exactly once. The inverse uses the first prefix where the first subset leads by one. For $h=0$ there are no violating pairs. Thus the count at $r$ is
$$
\binom nh\binom{n+r}h-\binom n{h+1}\binom{n+r}{h-1},
$$
with negative lower binomial indices interpreted as zero. Summing over $0\le r\le m$ by the hockey-stick identity gives
$$
\binom nh\binom{n+m+1}{h+1}
-\binom n{h+1}\binom{n+m+1}h.
$$
The adjacent-binomial identity simplifies this to the claimed fixed-weight sum, including the endpoint cases.

## Identify the total

Set $m=1$, apply identity 4, and sum over the weights. The preceding formula gives $\sum_{k<2^n}F_k(1)=2B_n$ where
$$B_n=\sum_{h=0}^n h!\binom nh\binom{n+2}h.$$
To identify $B_n$, write $r=n-h$. Then the exponential generating function is
$$
\sum_{n\ge0}B_n\frac{x^n}{n!}
=\sum_{r\ge0}\frac{x^r}{r!}\sum_{h\ge0}\binom{r+h+2}h x^h
=\frac{\exp(x/(1-x))}{(1-x)^3}.
$$
This is the derivative of $\frac{x}{1-x}\exp(x/(1-x))$, the defining exponential generating function of A052852. Therefore $B_n=\mathrm{A052852}(n+1)$ for every $n$, proving identity 3.

## Reproduction

Run the script below from the repository root. It independently evaluates the source recurrence for the triangle, the recurrence for A347205, tuple counts, the fixed-weight formula and the recurrence for A052852. It covers the first 4,096 rows and the nine evaluation points from 0 through 8. The general proof is the argument above.

    python3 -B kurkov-a358631/verify.py

Lean checks all four identities from the defining recurrences. For the fixed-weight sum the formal proof uses Pascal’s recurrence, and for the final total it uses the recurrence for partial injections. Both routes give the formulas proved above. Left to Solve’s official checker accepted the complete theorem with the standard Mathlib axioms. [Lean proof](Proof.lean) · [Submission for review](https://github.com/lefttosolve2/open-math-agents/pull/135364)

From a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run

    lake env lean /path/to/maths/kurkov-a358631/Proof.lean
