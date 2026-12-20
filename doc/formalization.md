# P = NP — formalization notes

## Main result

Theorem `thm:main`: **if Exact Cut reduces in polynomial time to minimum-weight vertex cover with independence edges on bipartite graphs, and that problem is solvable in polynomial time, then `P = NP`.** `exactCutLang` is the language of the encoded pairs (list of edges without loops, number `k`) such that some vertex set has exactly `k` edges with exactly one endpoint in it. `bipCoverLang` is the language of the encoded bipartite cover instances (vertex weights, ordinary edges, independence edges, bound) for which some feasible selection has weight at most the bound. The hypotheses are `ReducesToBipCover` and `BipCoverInP := InP bipCoverLang`.

## Proof

`Patricia.p_eq_np`: the inclusion of P in NP is the hypothesis `PSubNP`. For the other inclusion, `SourceNPComplete` gives a polynomial-time many-one reduction `r` from a language `L` in NP to `exactCutLang`, `ReducesToBipCover` gives `s` from `exactCutLang` to `bipCoverLang`, and a polynomial-time decider `d` for `bipCoverLang` (`BipCoverInP`) gives the decider `(d ∘ s) ∘ r` for `L`, polynomial-time by two uses of `CompPolyTimeBool`.

## Proved in Lean vs. Comparator scope

`comparator.json` checks the public declaration `Patricia.Public.p_eq_np` (`Challenge.lean` imports only Mathlib and contains the definitions and proofs of the modules, and `Solution.lean` proves the same statement from those modules).

| Paper | Declaration | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:main` | `p_eq_np` | Yes (`Patricia.Public.p_eq_np`) |

## Hypotheses

- **Cited, stated as hypotheses in Lean (`Patricia/CitedResults.lean`):** NP-completeness of Exact Cut (`SourceNPComplete`; Theorem `thm:source`, proved in the paper from MAX-CUT, Garey, Johnson and Stockmeyer 1976) and the polynomial-time many-one reduction from Exact Cut to the bipartite cover language (`ReducesToBipCover`).
- **Hypothesis of the main theorem:** the bipartite cover language is solvable in polynomial time (`BipCoverInP`).
- **Stated as hypotheses in Lean:** the composition of a polynomial-time computable map with a decider is polynomial-time (`CompPolyTimeBool`), and every language in P is in NP (`PSubNP`).
- **Not formalized:** the running time of any Turing machine.

## Toolchain

Lean `v4.33.1` with the Mathlib revision fixed in `lakefile.toml`.
