#set document(title: "The exact eventual period of the Morse-link numbers modulo powers of three", author: ("Vidvuds",))
#set page(paper: "a4", margin: (x: 23mm, y: 20mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 11.5pt)
#set par(leading: 0.63em)
#align(center)[#text(size: 18pt, weight: "bold")[The exact eventual period of the Morse-link numbers modulo powers of three] #v(3pt) Vidvuds]
#v(9pt)

*Theorem.* Let $L_n$ count plane Morse links of order $n$. For every $r >= 3$, the least eventual period of $L_n$ modulo $3^r$ is exactly $2 dot 3^(r-3)$. An eventual period is a positive shift that preserves every term from some index onward.

Postnikov proposed this period in Conjecture 4.3(1) [1]. Shader obtained the exact period for a restricted family of paths [3, Theorem 3.8]. Gao and Gu proved that the least eventual period divides this number [2, Theorem 4.8]. We obtain its exact value from the following stronger congruence. Put $t_k = 2 dot 3^k$ and $Delta_k(n) = L_(n+t_k) - L_n$. For $k >= 0$ and $n >= t_k$,
$ Delta_k(n) equiv cases(3^(k+3) & "if" n "is even", 0 & "if" n "is odd") quad (mod 3^(k+4)). $ <lift>
For $k = 0,1,2$ the congruence already holds for $n >= 1$.

*1. Three finite calculations.* By the weighted Dyck path formula [1], $L_n$ is the sum over nonnegative walks from height zero back to zero in $2n$ steps. An upward step starting at height $h$ has weight $(2h+1)^2$, and a downward step has weight one. Multiply the weights along each walk.

A walk visiting height five climbs from heights one and four. The two weights contribute $3^2 dot 9^2 = 729$, so these walks vanish modulo $729$. Retaining heights zero through four, the possible heights after an even number of steps are $0,2,4$. In this order the two-step transition and the initial row are
$ M = mat(1,9,0; 1,34,1225; 0,1,49), quad v_0=(1,0,0). $
For instance, a return to height two goes through height one or three and has total weight $9+25=34$. The first component of $v_n=v_0 M^n$ equals $L_n$ modulo $729$. For $k=0,1,2$ set $s_k=3^(k+3)$. Direct multiplication gives
#align(center)[#table(columns: 4, stroke: none, inset: (x: 8pt,y: 2pt), [$k$], [$t_k$], [$s_k$], [$(v_(1+t_k)-v_1) mod 3s_k$], [0], [2], [27], [$(0,27,27)$], [1], [6], [81], [$(0,81,81)$], [2], [18], [243], [$(0,243,243)$])]
Modulo three, right multiplication by $M$ interchanges $(0,1,1)$ and $(1,2,2)$. Thus the first component of the row difference alternates between zero and $s_k$ modulo $3s_k$, starting at $n=1$. This proves the three base cases of the shift congruence.

*2. A transfer matrix modulo three.* Let $A$ be the symmetric matrix indexed by nonnegative heights, with entries $A_(h,h+1) = A_(h+1,h) = 2h+1$ and zero elsewhere. Each closed walk crosses a given edge equally often in either direction, so its weight with these symmetric entries equals its original weight. Hence $L_n=(A^(2n))_(0,0)$. All powers and products below are banded, so each entry is a finite sum.

#pagebreak()
Set $B=A^4$. We claim $B^2 equiv B mod 3$ entrywise. The bonds at heights $1,4,7,...$ vanish modulo three, leaving one block of size two and then blocks of size three. In the first block $A^2=I$ modulo three. In a three-vertex block with edge weights $u,v in {1,-1}$ modulo three, its matrix $T$ satisfies $T^3=(u^2+v^2)T=2T$ modulo three. Consequently $T^4=2T^2$ and $T^8=T^4$ modulo three. This proves the claim on every block.

*3. Lifting the shift.* Write $X_k=B^(3^k)$ and $D_k=X_k-I$. For every $k>=0$ we have the entrywise divisibility
$ 3^(k+1) divides X_k D_k. $ <div>
The base case is the claim about $B$. For the induction put $X=X_k$. Then
$ X^3(X^3-I)= X(X-I) dot X^2(X^2+X+I). $
The last factor is $X^2(X-I)^2$ modulo three. Since $X$ is a positive power of an idempotent modulo three, $X(X-I) equiv 0 mod 3$. This supplies an additional factor of three and proves the divisibility claim.

For $n>=3t_k$, the matrix $A^(2n)$ contains a factor $X_k^3=A^(6t_k)$. Since $D_(k+1)=3D_k+3D_k^2+D_k^3$, the matrix
$ A^(2n)(D_(k+1)-3D_k) $
is divisible by $3^(k+5)$ whenever $k>=2$. Indeed, all factors commute, so the quadratic term contains $3(X_k D_k)^2$, and the cubic term contains $(X_k D_k)^3$. Their valuations are at least $2k+3$ and $3k+3$ respectively, both at least $k+5$. Taking the $(0,0)$ entry gives
$ Delta_(k+1)(n) equiv 3 Delta_k(n) quad (mod 3^(k+5)). $
As $3t_k=t_(k+1)$, induction from $k=2$ proves the shift congruence with the stated bound on $n$.

*4. Minimality.* Taking $k=r-3$ in the shift congruence shows that $P=2 dot 3^(r-3)$ is an eventual period modulo $3^r$. Every eventual period is even. Indeed the base case $k=0$ gives period two modulo $27$ from $n=1$, and $L_1=1$ and $L_2=10$ differ modulo $27$. For $r>=4$, take $k=r-4$ in the shift congruence. At every sufficiently large even $n$, shifting by $P/3$ changes the residue by exactly $3^(r-1)$ modulo $3^r$. Hence $P/3$ fails as an eventual period. The least eventual period divides every eventual period, by division with remainder on a common periodic tail. Every proper even divisor of $P$ divides $P/3$ when $r>=4$. For $r=3$, evenness alone gives minimality. $square$

#v(3pt)
#text(size: 9pt)[
[1] A. Postnikov, _Counting Morse curves and links_, §§2, 4. #link("https://math.mit.edu/~apost/papers/morse-brief.pdf")[Author's preprint]. \
[2] Y. Gao and A. Gu, _Arithmetic of weighted Catalan numbers_, §4. #link("https://arxiv.org/abs/1908.03914")[arXiv:1908.03914]. \
[3] S. Shader, _Weighted Catalan Numbers and Their Divisibility Properties_, §3. #link("https://math.mit.edu/documents/rsi/2013Shader.pdf")[Research paper].]
