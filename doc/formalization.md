# Triangle graph - formalization notes

## Main result

Theorem `thm:char`: **a set `F` of edges of the triangle graph is an edge dominating set if and only if (a) every edge `e = (u,v)` has `u` or `v` among the endpoints of `F`, (b) `u` or `w_e` is among them, and (c) `w_e` or `v` is among them; for an edge dominating set, no edge has both endpoints outside the endpoints of `F`, the edge `w_e - v` is in `F` when `u` is not an endpoint, and the edge `u - w_e` is in `F` when `v` is not an endpoint.** A graph is given by a relation `R`, where `R u v` means the edge is written with `u` first; `Edge R` is the type of its edges and `deg` counts the edges at a vertex. `HEdge` lists the edges (`border`, `lft`, `rgt`) with the weights `M`, `1/deg v`, `1/deg u`.

## Main theorem (`Patricia/Main.lean`)

`main_theorem` combines items (1)-(4) of the main theorem of the paper for `Cubic R`.

## Cubic graphs (`Patricia/Cubic.lean`)

For `Cubic R`, `cubic_optimum_global` gives the minimum weight `(n - ρ)/3` with `ρ = pack R` the largest 2-packing; `approx_of_ratio` gives the ratio `(4 - 1/c)/3` from a 2-packing with `ρ ≤ c |J|`; `approx_maximal` gives `6/5` from a maximal 2-packing; `approx_seven_sixths` gives `7/6` from a 2-packing with `ρ ≤ 2 |J|`; `approx_fifty_two_forty_fifths` gives `52/45` from a 2-packing with `ρ ≤ (15/8) |J|`.

## Proof

`Patricia.isEDS_iff`: an edge shares an endpoint with an edge of `F` exactly when one of its endpoints is covered, which gives the three conditions. `Patricia.free_spec`: for `u` not covered, `w_e` is covered by (b), and the only edge with endpoint `w_e` that does not have endpoint `u` is `w_e - v`. `Patricia.reduction_spec` combines both.

## Weights (`Patricia/Cost.lean`)

`cost I = pay I + sum over rest I of c0`. `lower_spec`: an edge dominating set without borders has weight at least `cost I` for the independent set `I` of vertices that are not endpoints. `upper_spec`: every independent set `I` has an edge dominating set without borders of weight at most `cost I`. `pay_eq`: for a graph without loops `pay I` is the number of vertices of `I` of positive degree. `F0_isEDS`, `border_weight`, `optimum_borderless`: the borders are not used when `M` exceeds the weight of all left and right edges.

## Proved in Lean vs. Comparator scope

`comparator.json` checks the public declaration `Patricia.Public.reduction_spec` (`Challenge.lean` imports only Mathlib and contains the definitions and proofs of the modules `Semantics` and `Reduction`, and `Solution.lean` proves the same statement from those modules).

| Paper | Declaration | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:char` | `reduction_spec` | Yes (`Patricia.Public.reduction_spec`) |
| Theorem `thm:basic` | `F0_isEDS`, `border_weight`, `optimum_borderless` | No (proved in `Patricia/Cost.lean`) |
| Theorem `thm:lower` | `lower_spec` | No (proved in `Patricia/Cost.lean`) |
| Theorem `thm:upper` | `upper_spec` | No (proved in `Patricia/Cost.lean`) |
| Theorem `thm:pay` | `pay_eq` | No (proved in `Patricia/Cost.lean`) |
| Lemma `lem:cost`, `lem:packing`, `lem:exchange`, Theorem `thm:optimum`, Corollary `cor:hard` | `cost_eq`, `cost_packing`, `four_le`, `exists_packing_le`, `cubic_optimum_global`, `optimum_global_ge`, `pack_ge_iff` | No (proved in `Patricia/Cubic.lean`) |
| Theorems `thm:construct`, `thm:ratio`, Lemma `lem:maximal`, Corollaries `cor:six-fifths`, `cor:seven-sixths` | `eds_of_packing`, `approx_of_ratio`, `maximal_card`, `approx_maximal`, `approx_maximal_seven_sixths`, `approx_seven_sixths`, `approx_fifty_two_forty_fifths` | No (proved in `Patricia/Cubic.lean`) |

## Hypotheses

The theorems of `Reduction` and `Cost` have none. The theorems of `Cubic` assume `Cubic R`: no loops, no two written edges on the same pair of vertices, all degrees equal to 3.

## Prove2.me

The theorem `Patricia.reduction_spec` is prepared for Prove2.me.
