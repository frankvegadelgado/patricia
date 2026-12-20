# P = NP — formalization notes

## Main result

Theorem `thm:main`: **if MAX-CUT reduces in polynomial time to unconstrained maximum-weight vertex cover with independence edges on bipartite graphs, then `P = NP`.** `maxCutLang` is the language of the encoded pairs (list of edges without loops, number `c`) such that some set of vertices has at least `c` edges with exactly one endpoint in it. `bipCoverLang` is the language of the encoded bipartite cover instances (vertex weights, ordinary edges, independence edges, bound) for which some feasible selection has weight at least the bound. The hypotheses are `ReducesToBipCover` and `BipCoverInP := InP bipCoverLang`.

## Proof

`Patricia.p_eq_np`: the inclusion of P in NP is the hypothesis `PSubNP`. For the other inclusion, `SourceNPComplete` gives a polynomial-time many-one reduction `r` from a language `L` in NP to `maxCutLang`, `ReducesToBipCover` gives `s` from `maxCutLang` to `bipCoverLang`, and a polynomial-time decider `d` for `bipCoverLang` (`BipCoverInP`) gives the decider `(d ∘ s) ∘ r` for `L`, polynomial-time by two uses of `CompPolyTimeBool`.

## Proved in Lean vs. Comparator scope

`comparator.json` checks the public declaration `Patricia.Public.p_eq_np` (`Challenge.lean` imports only Mathlib and contains the definitions and proofs of the modules, and `Solution.lean` proves the same statement from those modules).

| Paper | Declaration | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:main` | `p_eq_np` | Yes (`Patricia.Public.p_eq_np`) |

## Hypotheses

- **Cited, stated as hypotheses in Lean (`Patricia/CitedResults.lean`):** NP-completeness of MAX-CUT (`SourceNPComplete`) and the polynomial-time many-one reduction from MAX-CUT to the bipartite cover language (`ReducesToBipCover`).
- **Cited, stated as a hypothesis in Lean:** the bipartite cover language is solvable in polynomial time (`BipCoverInP`; Theorem `thm:bipP`, proved in the paper by a minimum cut, Ford and Fulkerson 1962, Picard 1976).
- **Stated as hypotheses in Lean:** the composition of a polynomial-time computable map with a decider is polynomial-time (`CompPolyTimeBool`), and every language in P is in NP (`PSubNP`).
- **Not formalized:** the running time of any Turing machine.

## Prove2.me

The theorem `Patricia.p_eq_np` is on Prove2.me: https://prove2.me/theorems/40f4b928-9482-5096-8c10-02b8fe24faf1
