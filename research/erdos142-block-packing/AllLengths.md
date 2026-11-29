# The longest arithmetic progression crossing geometric intervals

Fix integers $q,k\ge 2$ and $0\le a<b\le qa$. For $j\ge 0$ let $I_j=(a q^j,b q^j]\cap\mathbb N$. A progression *crosses* if all its terms belong to the union and at least two terms lie in different intervals. All progressions below have positive common difference.

Put $D=q-1$, $g=qa-b$ and $W=\lfloor kD/q\rfloor$. Then **every $k$-term progression in the union lies in a single interval if and only if**

$$D b\le W g.$$

Equality gives confinement. For touching intervals ($b=qa$) there are crossings at every finite length. For $g>0$ put $H=\lfloor(Db-1)/g\rfloor$. The greatest number of terms in a crossing progression is exactly

$$M=1+H+\lfloor H/D\rfloor.$$

Indeed, a crossing exists precisely when $\lfloor kD/q\rfloor\le H$, or $kD<(H+1)q$. The greatest such integer is $M$. For $(q,a,b)=(2,2,3)$ the five terms $3,24,45,66,87$ meet four blocks. The formula gives $M=5$. For $(3,3,8)$ it gives $M=23$. [Lean proof](Erdos142AllLengths.lean) · [Boundary checks](Audit.lean)

## Proof

Write $k-1=tq+v$ with $0\le v<q$. Then $W=v+tD$, and $k=(t+1)+W$.

**Confinement.** Suppose $Db\le Wg$. Consider a progression crossing into its last occupied block $I_{j+1}$. Its common difference exceeds $gq^j$. All earlier terms are positive and at most $bq^j$. Since $W\le(t+1)D$, we have $b\le(t+1)g$, and at most $t+1$ earlier terms fit. The last block has width $q(b-a)q^j$. The same hypothesis gives $q(b-a)=Db-g\le(W-1)g$, allowing at most $W-1$ terms there. Together these bounds permit at most $k-1$ terms.

**Crossing construction.** Now suppose $Db>Wg$. Set $A=W+D$, $B=qW$, so $Ba<Ab$. The model progression $z_i=v+iD$ for $0\le i<k$ starts below $A$ and ends at $B$. Multiplication by $q=D+1$ preserves its residue modulo $D$. For each positive $z_i$, choose the least $e_i\ge0$ such that $z_i q^{e_i}\ge A$. If $e_i>0$, the preceding power is congruent to $W$ modulo $D$ and lies below $W+D$, hence it is at most $W$. If $e_i=0$, use $z_i\le B$. Thus

$$A\le z_i q^{e_i}\le B.$$

To recover the prescribed open left and closed right endpoints with integers, choose $m\ge1$ with $T=q^m\ge A(B+b)$, and take $s=\lfloor aT/A\rfloor+1$. Then $aT<As$ and $Bs+b\le bT$. The upper bound follows from $Ba+1\le Ab$. Choose a common exponent $E\ge\max e_i$. The terms

$$x_i=b+s q^E z_i$$

form one integer progression. Each positive $z_i$ puts $x_i$ in $I_{m+E-e_i}$. If $z_i=0$, then $x_i=b\in I_0$. The last term has $e_{k-1}=0$. The first term lies in an earlier block, since $z_0<A$ and $m\ge1$. This constructs a crossing under every strict violation of the criterion.

## A finite bound for Erdős #142

Let $r_\ell(N)$ be the maximum size of an $\ell$-term-progression-free subset of $\{1,\ldots,N\}$. At equality in the criterion, take $a=(W+D)n$ and $b=qWn$. Independent extremal sets in successive blocks have a progression-free union for every $\ell\ge k$. Translating the union gives, for $n,J\ge0$,

$$\sum_{j=0}^J r_\ell\big(D(W-1)n q^j\big)\le r_\ell\big((qWq^J-(W+D))n\big).$$

For $k=6$ and $q=2$ one may use $(a,b)=(2n,3n)$. For every $\ell\ge6$ this yields

$$\sum_{j=0}^{J}r_\ell(n2^j)\le r_\ell\big((3\cdot2^J-2)n\big).$$

For $J=2$, sets of sizes $r_\ell(n),r_\ell(2n),r_\ell(4n)$ therefore fit in length $10n$. The earlier four-term construction uses $13n$ at these three scales. At length six, among separated dyadic blocks of initial width $n$, the smallest admissible offset is exactly $a=2n$. Substituting $b=a+n$ into the criterion gives $a+n\le3(a-n)$, equivalently $2n\le a$. The asymptotic formula for $r_\ell(N)$ asked for in Erdős #142 remains open. [Boundary checks](Audit.lean) · [Problem statement](https://www.erdosproblems.com/142)

## Prior work and verification

Earlier contributions in this fork treated $3\le k\le q$, then $q<k\le2q$, then further families above $2q$. Brown and Freedman studied arithmetic progressions in lacunary sets. The equivalence above accounts for every length in this particular family of geometric intervals. [PR #1](https://github.com/qtyan0721/open-math-agents/pull/1) · [PR #2](https://github.com/qtyan0721/open-math-agents/pull/2) · [PR #3](https://github.com/qtyan0721/open-math-agents/pull/3) · [Brown and Freedman](https://www.sfu.ca/~vjungic/tbrown/tom-39.pdf)

The human contributor selected Erdős #142 and requested publication. OpenAI Codex (GPT-6) developed the proof and its Lean formalization. The replay uses Lean 4.33.1 and the same Formal Conjectures revision as Left to Solve. [Reproduction instructions](README.md#reproduce-the-verification) · [Research handoff](https://github.com/lefttosolve2/open-math-agents/issues/16019)
