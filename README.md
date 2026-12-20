# P = NP

Lean 4 formalization and manuscript (`doc/paper.tex`). MAX-CUT reduces to monotone MAX-2SAT by replacing every edge `{u, v}` by the two clauses `(u ∨ v)` and `(¬u ∨ ¬v)`: a partition with `c` crossing edges satisfies exactly `|E| + c` clauses (Theorem `thm:reduction`). The instances created in this way form the edge-clause family of monotone MAX-2SAT: the clauses of a graph `G` (both clauses for every edge) and a threshold `m`, asking whether some assignment satisfies at least `m` clauses. MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976). If the edge-clause family is solvable in polynomial time, then `P = NP` (Theorem `thm:main`).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves, what `comparator.json` checks, what is cited. |
| `formalization.yaml` | Machine-readable inventory. |
| `Patricia/Semantics.lean` | Cut size, satisfied clauses, the injective encoding of instances, the language `maxCutLang`, and the classes P, NP and NP-complete on bit strings. |
| `Patricia/Reduction.lean` | The edge-clause family `edgeClauseLang`, the reduction from MAX-CUT to it and its correctness (Theorem `thm:reduction`). |
| `Patricia/Bipartite.lean` | Bipartite graphs with normal and independence edges: the linear program is integral (Theorem `thm:bip`). |
| `Patricia/CoverGadget.lean` | Vertex cover with independence edges encodes MAX-CUT: a selection of cost at most `k` exists iff some partition has at least `3|E| - k` crossing edges (Theorem `thm:cover`). |
| `Patricia/CitedResults.lean` | The cited facts as hypotheses and Theorem `thm:main`. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Standalone challenge and its solution for the public theorems, compared by `lake comparator`. |
| `scripts/` | Lean and comparator checks and the declaration-graph extraction. |
| `prove2me/` | Generation and upload of the Prove2.me platform tree (`platform_main`). |

## Lean theorems and Comparator scope

| Paper | Lean (`Patricia`) | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:reduction` | `satCount_reduceClauses`, `reduce_correct`, `reduceBits_iff` | Yes (`Patricia.Public.satCount_reduceClauses`, `Patricia.Public.reduce_correct`, `Patricia.Public.reduceBits_iff`) |
| Theorem `thm:main` | `p_eq_np` | Yes (`Patricia.Public.p_eq_np`) |
| Theorem `thm:cover` | `gadget_partition`, `gadget_cost_lower`, `gadget_of_partition`, `gadget_iff`, `gadget_iff_cut` | Yes (`Patricia.Public.gadget_iff_cut`) |
| Theorem `thm:bip` | `bip_step`, `bip_round`, `bipartite_lp_integral`, `bipartite_lp_optimal_integral` | Yes (`Patricia.Public.bipartite_lp_integral`, `Patricia.Public.bipartite_lp_optimal_integral`) |

## Cited results and hypotheses in Lean

`Patricia/CitedResults.lean` states the facts that are not proved in Lean as explicit hypotheses; no axioms are used.

- `SourceNPComplete`: MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976).
- `ReductionPolyTime`: the reduction on bit strings is computable in polynomial time.
- `CompPolyTime`: the composition of two polynomial-time computable maps is polynomial-time computable.
- `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time decider is a polynomial-time decider.
- `PSubNP`: every language in P belongs to NP.

## Prove2.me

The theorem `Patricia.p_eq_np` is uploaded to Prove2.me with the title `P = NP`. The tree `prove2me/platform_main` is generated from the Lean sources by `prove2me/generate.py` (workflow `.github/workflows/thm-main.yml`) and uploaded by `prove2me/upload.py`.

## Building and verifying

```bash
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

## Compiling the paper

From the `doc` folder: `pdflatex paper`, `bibtex paper`, `pdflatex paper`, `pdflatex paper`.

## License

Apache-2.0 (`LICENSE`).
