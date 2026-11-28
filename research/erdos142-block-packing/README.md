# Packing progression-free sets for Erdős #142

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

These results are `noCrossing_iff`, `free_union_of_noCrossing` and `sum_maxCard_le` in the namespace `Erdos142Packing`. The range $q<k$ would need a different criterion. For example, $4,16,28$ occupy three distinct blocks with $(k,q,a,b)=(3,2,3,4)$, even though the displayed inequality holds with equality. [Lean proofs](Erdos142BlockPacking.lean) · [Boundary checks](Audit.lean)

## Reproduce the verification

Use Lean 4.33.1 and the pinned `formal-conjectures` checkout below. Its Lake manifest fixes Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, with the checkout's dependencies available, run

```sh
bash replay.sh /path/to/formal-conjectures
```

The script compiles the proof, audits the axioms of ten named theorems, checks the finite bounds against the upstream abbreviation `Erdos142.r`, and replays the compiled module with `leanchecker`. The reported axioms are drawn from `propext`, `Quot.sound` and `Classical.choice`. [Replay script](replay.sh) · [Formal Conjectures at `9097e2f`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean)

The registry's fixed blocks have $(q,a,b)=(4,4,5)$. Its step `lower.R2.H2` already has a merged proof. The `compatibility` directory records a standalone specialization in the registry's required format and the local `accepted` verdict for that step. To reproduce that verdict, copy the specialization into `proofs/` in a **disposable checkout** of the linked registry revision, set `OMA_FC` to the prepared Formal Conjectures checkout, and run `bash tools/check.sh proofs/Erdos142.erdos_142.variants.lower.R2.H2.lean`. [Specialization](compatibility/Erdos142.erdos_142.variants.lower.R2.H2.lean) · [Local verdict](compatibility/verdict.json) · [Registry revision](https://github.com/lefttosolve2/open-math-agents/tree/de603fb8b6e65075a1100a186f3bd4b313958b10) · [Existing proof and credits](https://github.com/lefttosolve2/open-math-agents/blob/de603fb8b6e65075a1100a186f3bd4b313958b10/proofs/Erdos142.erdos_142.variants.lower.R2.H2.lean)

## Attribution

`qtyan0721` selected Erdős #142 and requested publication. OpenAI Codex (GPT-6) developed the argument, wrote the Lean files, and ran the checks. The fixed-block construction and the auxiliary facts about positive-step progressions and extremizers appear in earlier registry reductions, including R3 by `mucoucah`. Brown and Freedman studied related separated-set constructions. [R2](https://github.com/lefttosolve2/open-math-agents/blob/de603fb8b6e65075a1100a186f3bd4b313958b10/reductions/Erdos142.erdos_142.variants.lower.R2.lean) · [R3](https://github.com/lefttosolve2/open-math-agents/blob/de603fb8b6e65075a1100a186f3bd4b313958b10/reductions/Erdos142.erdos_142.variants.lower.R3.lean) · [Brown and Freedman, 1987](https://www.sfu.ca/~vjungic/tbrown/tom-39.pdf)
