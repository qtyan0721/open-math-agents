# Three palettes for dyadic covers

Let a color class be a set containing no nonconstant three-term arithmetic progression. If a finite set of positive integers has a cover by at most $c$ color classes on each interval $(2u,4u]$, $u=1,2,4,\dots$, then it has a cover by $3c$ color classes in total for every integer $c\ge1$. Covers may overlap. The proof restricts the global color classes to the original set. It does not require the set itself to avoid four-term progressions.

The cuts are $0,1,2,3,4,6,8,12,16,\dots$. Split each full interval at $3u$ and cycle three palettes on consecutive pieces, including the initial singletons. If two pieces with the same palette are $(L_i,U_i]$ and $(L_j,U_j]$ in this order, then $2U_i\le L_j$ and $U_j+U_i\le2L_j$. Suppose $x<y<z$ with $x+z=2y$ have the same color. A jump from the piece of $y$ to a later piece for $z$ would give $z>2y$. If $y,z$ occupy the same piece but $x$ occupies an earlier one, then $x+z\le2L_j<2y$. Thus a monochromatic triple would lie in a single piece.

## Sharpness for one local color

Take $S=\{1,3,5,9,10,15,17,19,29\}$. It has no four-term progression. The nonempty full shells intersect it in $\{3\}$, $\{5\}$, $\{9,10,15\}$ and $\{17,19,29\}$. All four are three-term-free. A global three-color partition is $\{1,3,9,10\}$, $\{5,15,17\}$, $\{19,29\}$.

Here is a short check that two colors cannot suffice. Call the color of 1 red. Two points of the same color in a triple force the third to take the other color.

| Case | Forced colors in order | Contradictory triple |
| --- | --- | --- |
| 5 red | 3 and 9 blue, 15 red, 10 and 29 blue, 17 and 19 red | 15, 17, 19 red |
| 5 blue, 15 red | 29 blue, 17 red, 19 and 9 blue | 9, 19, 29 blue |
| 5 blue, 15 blue | 10 red, 19 blue, 17 red, 9 blue, 3 red | 3, 10, 17 red |

The Lean certificate checks all 512 subsets for the first of two colors and formally converts that check into a statement about arbitrary covers. This finite check is only for the lower example. The upper theorem holds at every scale. Optimality of $3c$ for each individual $c\ge2$ remains open here.

## Consequence for the Erdős 142 lower variant

Write $E(T)$ for the number of distinct nonconstant three-term progressions in $T$. If $6k$ colors fail globally, $k\ge1$, one full shell $T$ both fails to admit a $2k$-color cover and satisfies $2E(T)>k^3(k+1)$. Otherwise the global theorem with $c=2k$ or the registered alteration bound on $T$ would give a cover. This improves the earlier obstruction at $8k+1$ global colors. The squared palette loss in passing from a uniform shell estimate to the whole set is now 9.

The accompanying registry reduction concerns the dense, triple-rich intermediate problem. Its parameter $k=\lfloor\sqrt{\lfloor N/|S|\rfloor}\rfloor+1$ uses the density of the whole set. It suffices to give an absolute-constant multiple of $k$ colors on each shell exceeding the triple threshold. That estimate and the original asymptotic formula for $r_k(N)$ remain open in this work. The reduction and the obstruction also say where any counterexample to such a covering estimate must concentrate.

Based on the alteration estimate in [upstream PR 41693](https://github.com/lefttosolve2/open-math-agents/pull/41693) and the geometric work in [fork PR 3](https://github.com/qtyan0721/open-math-agents/pull/3). The broad question is [Erdős problem 142](https://www.erdosproblems.com/142). Human research direction and publication request by @qtyan0721. Mathematical development, computation and Lean formalization assisted by OpenAI Codex (GPT-6).

## Choice of research direction

| Candidate within #142 | Decision |
| --- | --- |
| Reduce the loss when gluing dyadic covers | Selected. It strengthens two previous estimates at once, uses the existing interval and covering machinery, and admits an unconditional finite theorem. |
| Establish a lower example under four-term avoidance | Included as the matching lower bound at one local color. The small example can be checked exhaustively and by hand. |
| Prove the local cover estimate for all dense sets | Retained as the open step. The existing alteration theorem covers only the shells below a specific triple threshold. |
| Formalize the proposed counterexample to the dense-cover step | Deferred. The task board outlines a construction using hypergraph containers, random sampling and iteration. Its unverified ingredients make it a much larger formalization. |
| Determine sharpness at each fixed local budget above one | Deferred. The nine-point obstruction gives no lower bound of $3c$ for a specified $c\ge2$. The current result is already sharp as a uniform multiplicative estimate. |

## Verification

Use Lean 4.33.1 with the registry-pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run the registry checker on the submitted reduction to install its parent imports, then run `bash replay_palettes.sh /path/to/formal-conjectures` here. The script rebuilds the fork dependencies from source, prints the axiom dependencies and replays the three new proof modules with `leanchecker`.
