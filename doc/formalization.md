# P = NP — formalization notes

## Main result

Theorem `thm:main`: **if the edge-clause family of monotone MAX-2SAT is solvable in polynomial time, then `P = NP`.** The edge-clause family (`edgeClauseLang`) is the language of the pairs of the clauses `(u ∨ v)` and `(¬u ∨ ¬v)` of every edge of a graph and a threshold `m` such that some assignment satisfies at least `m` of them; it is not all of monotone MAX-2SAT. Theorem `thm:reduction` reduces MAX-CUT to it: every edge `{u, v}` becomes the clauses `(u ∨ v)` and `(¬u ∨ ¬v)`, and a partition with `c` crossing edges satisfies exactly `|E| + c` clauses.

## Proof

`Patricia.satCount_reduceClauses` counts the satisfied clauses by induction on the edges. `Patricia.reduce_correct` turns it into the equivalence of "some partition has at least `k` crossing edges" and "some assignment satisfies at least `|E| + k` clauses". `Patricia.reduceBits_iff` (MAX-CUT to `edgeClauseLang`) extends this to bit strings with the injectivity of the encoding (`encodeInstance_inj`); inputs that are not encodings of a graph go to the instance `(1, [])`, which has no satisfying assignment. `Patricia.p_eq_np`: the inclusion of P in NP is the hypothesis `PSubNP`. For the other inclusion, `SourceNPComplete` gives a polynomial-time many-one reduction `r` from a language `L` in NP to MAX-CUT, `reduceBits ∘ r` is polynomial-time by `ReductionPolyTime` and `CompPolyTime`, and a polynomial-time decider `d` for the edge-clause family gives the decider `d ∘ (reduceBits ∘ r)` for `L`, polynomial-time by `CompPolyTimeBool`.

## Bipartite graphs with normal and independence edges

Theorem `thm:bip` (`Patricia/Bipartite.lean`): for a bipartite graph whose edges are normal (`x u + x v ≥ 1`) or independence (`x u + x v = 1`), every feasible real point `x` with `0 ≤ x ≤ 1` is replaced by a feasible `0/1` point of no larger cost. `bip_step` moves along `±1` on the fractional vertices (sign by side) to the first coordinate that becomes integral, and `bip_round` iterates it on the number of fractional coordinates. The polynomial-time solvability of linear programs (Khachiyan 1979) is cited in the paper and not formalized.

## Vertex cover with independence edges and MAX-CUT

Theorem `thm:cover` (`Patricia/CoverGadget.lean`): for an oriented graph in which every edge's tail has an incoming edge and every edge's head has an outgoing edge, the graph `H` (a path `a - b - c` with weights `1, 2, 1` per edge and independence edges `a_e - c_f` for `tail e = head f`) has a feasible selection of cost at most `k` iff some partition has at least `3|E| - k` crossing edges. Lemma `lem:orient` (an orientation with no source and no sink exists for every cubic graph) and the NP-hardness of MAX-CUT on cubic graphs (Yannakakis 1978) are in the paper and not formalized.

## Proved in Lean vs. Comparator scope

`comparator.json` checks the public declarations `Patricia.Public.satCount_reduceClauses`, `Patricia.Public.reduce_correct`, `Patricia.Public.reduceBits_iff` and `Patricia.Public.p_eq_np`, `Patricia.Public.bipartite_lp_integral` and `Patricia.Public.bipartite_lp_optimal_integral` and `Patricia.Public.gadget_iff_cut` (`Challenge.lean` imports only Mathlib and contains the definitions and proofs of the three modules, and `Solution.lean` proves the same statements from those modules).

| Paper | Declaration | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:reduction` | `satCount_reduceClauses`, `reduce_correct`, `reduceBits_iff` | Yes (`Patricia.Public.satCount_reduceClauses`, `Patricia.Public.reduce_correct`, `Patricia.Public.reduceBits_iff`) |
| Theorem `thm:main` | `p_eq_np` | Yes (`Patricia.Public.p_eq_np`) |
| Theorem `thm:cover` | `gadget_partition`, `gadget_cost_lower`, `gadget_of_partition`, `gadget_iff`, `gadget_iff_cut` | Yes (`Patricia.Public.gadget_iff_cut`) |
| Theorem `thm:bip` | `bip_step`, `bip_round`, `bipartite_lp_integral`, `bipartite_lp_optimal_integral` | Yes (`Patricia.Public.bipartite_lp_integral`, `Patricia.Public.bipartite_lp_optimal_integral`) |

## Hypotheses

- **Cited, stated as a hypothesis in Lean (`Patricia/CitedResults.lean`):** NP-completeness of MAX-CUT (`SourceNPComplete`; Garey, Johnson and Stockmeyer 1976).
- **Stated as hypotheses in Lean:** the reduction `reduceBits` is computable in polynomial time (`ReductionPolyTime`), the composition of polynomial-time computable maps with each other (`CompPolyTime`) and with a decider (`CompPolyTimeBool`) is polynomial-time, and every language in P is in NP (`PSubNP`).
- **Not formalized:** the running time of any Turing machine.

## Toolchain

Lean `v4.33.1` with the Mathlib revision fixed in `lakefile.toml`.
