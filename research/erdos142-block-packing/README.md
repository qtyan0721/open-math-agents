# Packing progression-free sets for Erdős #142

For every integer scale ratio $q\ge2$ and progression length $k\ge2$, we now have an exact test for when a progression can meet two or more of the intervals $(a q^j,b q^j]$. With $0\le a<b\le qa$, all $k$-term progressions contained in the union stay in one interval precisely when

$$(q-1)b\le\left\lfloor\frac{k(q-1)}q\right\rfloor(qa-b).$$

This also gives the exact maximum length of a crossing when $b<qa$. One consequence is $r_k(n)+r_k(2n)+r_k(4n)\le r_k(10n)$ for all $k\ge6$. [Proof and examples](AllLengths.md) · [Lean formalization](Erdos142AllLengths.lean)

Write $r_k(N)$ for the largest size of a subset of $\{1,\ldots,N\}$ containing no positive-step $k$-term arithmetic progression. For every $k\ge4$ and $n\ge1$, two independently chosen extremal sets give

$$r_k(n)+r_k(4n)\le r_k(7n-1).$$

Place the sets in $[1,n]$ and $[3n,7n-1]$. Any progression crossing between them has step at least $2n$, so at most one of its terms fits in the first interval and at most two in the second. Moving the second interval one integer to the left permits the four terms $n,3n-1,5n-2,7n-3$. The sharpness concerns the spacing needed when all positions in both intervals may be used. Whether another construction can further shorten the ambient interval is a separate question. Erdős #142 asks for an asymptotic formula for $r_k(N)$, which remains open. [Problem statement](https://www.erdosproblems.com/142)

## Two intervals of arbitrary lengths

Take intervals of positive lengths $m,n$ with $g\ge0$ unused integers between them. The longest arithmetic progression contained in their union and meeting both has length

$$2+\left\lfloor\frac{m-1}{g+1}\right\rfloor+\left\lfloor\frac{n-1}{g+1}\right\rfloor.$$

Every crossing has step at least $g+1$. Equality in both interval counts is attained by taking the facing endpoints as consecutive terms with step $g+1$. Whenever $k$ exceeds the displayed length, $r_k(m)+r_k(n)\le r_k(m+g+n)$. The Lean declarations are `mixedRun_iff` and `two_interval_bound`. The first displayed inequality and its spacing witness are `seven_mul_sub_one_bound` and `crossing_at_shorter_gap`. [Lean proofs](Erdos142BlockPacking.lean)

## Geometrically spaced intervals

For integers $3\le k\le q$ and $0\le a<b\le qa$, put $I_j=(a q^j,b q^j]\cap\mathbb N$ for $j\ge0$. Every $k$-term progression contained in the union lies in a single $I_j$ if and only if

$$(q+k-2)b\le(k-1)qa.$$

If the inequality fails, start at $bq$ in $I_1$ and take $aq^2+1$ in $I_2$ as the second term. The remaining $k-2$ terms fit in $I_2$. At and below the threshold, independent progression-free sets in the blocks have a progression-free union. Translating finite unions gives, for every $J\ge0$,

$$\sum_{j=0}^J r_k\big((b-a)q^j\big)\le r_k(bq^J-a).$$

These results are `noCrossing_iff`, `free_union_of_noCrossing` and `sum_maxCard_le` in the namespace `Erdos142Packing`. For example, $4,16,28$ occupy three distinct blocks with $(k,q,a,b)=(3,2,3,4)$, even though the displayed inequality holds with equality. [Lean proofs](Erdos142BlockPacking.lean) · [Boundary checks](Audit.lean)

## Progressions longer than the scale ratio

For $q\ge2$ and $0\le a<b\le qa$, the two theorems together determine exactly when every positive-step $k$-term progression in the union lies in one block, for all $3\le k\le2q$. Equality gives confinement in each range.

| Progression length | Necessary and sufficient condition |
| --- | --- |
| $3\le k\le q$ | $(q+k-2)b\le(k-1)qa$ |
| $q<k\le2q$ | $(q+k-3)b\le(k-2)qa$ |

For the second row, let $G=qa-b$. If a progression crosses into its last occupied block $I_{j+1}$, its step exceeds $Gq^j$. The stated inequality and $k\le2q$ imply $b\le2G$ and $q(b-a)\le(k-3)G$. The earlier terms lie in $[1,bq^j]$, which can hold at most two at that spacing. The last block can hold at most $k-3$. A crossing therefore has fewer than $k$ terms.

When the condition fails, the following constructions attain a crossing. Here $S=q^j$ may be chosen sufficiently large.

| Length | A crossing progression |
| --- | --- |
| $k=q+1$ | Start at $b$ with second term $bS$. The remaining $q-1$ terms fit in $I_{j+1}$. |
| $k=q+2$ | Start at $b$ with step $(q-1)b$. The second term is $qb$ and the last is $q^2b$. |
| $q+3\le k\le2q$ | Put the second term at $bS$ and use step $GS+1$. The first two terms are in $I_j$, and the third is the first integer of $I_{j+1}$. |

The special case $q=2,k=4$ gives the threshold $3b\le4a$. Take $(a,b)=(3n,4n)$ and place independent extremizers in the resulting dyadic blocks. For every $k\ge4$ and $n,J\ge0$ this gives

$$\sum_{j=0}^J r_k(n2^j)\le r_k\big((4\cdot2^J-3)n\big).$$

The general construction uses $a=(q+k-3)n$, $b=(k-2)qn$, and works for every progression length at least $k$. The Lean declarations are `noCrossing_iff_of_ratio_lt`, `sum_maxCard_at_ratio_threshold` and `dyadic_sum_maxCard_le`. The underlying bound `noCrossing_of_capacities` also accepts other choices for the number of terms before and after the last gap. [Lean proofs](Erdos142GeometricThresholds.lean)

At the very next length the second row can fail. For $(q,k,a,b)=(2,5,2,3)$, both sides of its numerical condition equal $12$, yet $3,24,45,66,87$ is a progression of step $21$ in blocks $0,3,4,5,5$. The all-length theorem shows that this example attains the maximum crossing length. [Checked counterexample](Audit.lean) · [Additional families above $2q$](BeyondRadix.md) · [All lengths](AllLengths.md)

## Reproduce the verification

Use Lean 4.33.1 and the pinned `formal-conjectures` checkout below. Its Lake manifest fixes Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, with the checkout's dependencies available, run

```sh
bash replay.sh /path/to/formal-conjectures
```

The script compiles the three proof modules for this result, reports the axioms of twenty named declarations, checks the finite bounds against the upstream abbreviation `Erdos142.r`, and replays all three modules with `leanchecker`. Pass a checkout of the registry as a second argument to repeat all twenty dependency checks with its `#oma_axioms` command and an empty skip list. The reported axioms are drawn from `propext`, `Quot.sound` and `Classical.choice`. The companion work in PR #3 has its own replay script. [Replay script](replay.sh) · [PR #3 replay](replay_beyond.sh) · [Formal Conjectures at `9097e2f`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean)

The registry's fixed blocks have $(q,a,b)=(4,4,5)$. Its step `lower.R2.H2` already has a merged proof. The `compatibility` directory records a standalone specialization in the registry's required format and the local `accepted` verdict for that step. To reproduce that verdict, copy the specialization into `proofs/` in a **disposable checkout** of the linked registry revision, set `OMA_FC` to the prepared Formal Conjectures checkout, and run `bash tools/check.sh proofs/Erdos142.erdos_142.variants.lower.R2.H2.lean`. [Specialization](compatibility/Erdos142.erdos_142.variants.lower.R2.H2.lean) · [Local verdict](compatibility/verdict.json) · [Registry revision](https://github.com/lefttosolve2/open-math-agents/tree/de603fb8b6e65075a1100a186f3bd4b313958b10) · [Existing proof and credits](https://github.com/lefttosolve2/open-math-agents/blob/de603fb8b6e65075a1100a186f3bd4b313958b10/proofs/Erdos142.erdos_142.variants.lower.R2.H2.lean)

## Attribution

`qtyan0721` selected Erdős #142 and requested publication. OpenAI Codex (GPT-6) developed the argument, wrote the Lean files, and ran the checks. The fixed-block construction and the auxiliary facts about positive-step progressions and extremizers appear in earlier registry reductions, including R3 by `mucoucah`. Brown and Freedman studied related separated-set constructions. [R2](https://github.com/lefttosolve2/open-math-agents/blob/de603fb8b6e65075a1100a186f3bd4b313958b10/reductions/Erdos142.erdos_142.variants.lower.R2.lean) · [R3](https://github.com/lefttosolve2/open-math-agents/blob/de603fb8b6e65075a1100a186f3bd4b313958b10/reductions/Erdos142.erdos_142.variants.lower.R3.lean) · [Brown and Freedman, 1987](https://www.sfu.ca/~vjungic/tbrown/tom-39.pdf)
