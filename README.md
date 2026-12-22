# The triangle graph of a graph and its edge dominating sets

Lean 4 formalization and manuscript (`doc/paper.tex`). Every edge `e = (u,v)` of a graph is written once with a first endpoint. The triangle graph has, for every edge `e = (u,v)`, a new vertex `w_e`, the edge `u - v` of weight `M`, the edge `u - w_e` of weight `1/deg(v)` and the edge `w_e - v` of weight `1/deg(u)`. A set of edges is an edge dominating set if and only if the endpoints of the set contain an endpoint of every edge of the triangle graph; the vertices of the graph that are not endpoints form an independent set, and the weight of an edge dominating set without borders is bounded below and above by `cost(I)` for independent sets `I` (Theorems `thm:char`, `thm:lower`, `thm:upper`, formalized as `Patricia.reduction_spec`, `Patricia.lower_spec`, `Patricia.upper_spec`).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves and what `comparator.json` checks. |
| `formalization.yaml` | Machine-readable inventory. |
| `Patricia/Semantics.lean` | The edges, the degree, the triangle graph, its weights, edge dominating sets. |
| `Patricia/Reduction.lean` | `isEDS_iff`, `free_spec` and `reduction_spec`. |
| `Patricia/Cost.lean` | The weights of edge dominating sets: `F0_isEDS`, `border_weight`, `optimum_borderless`, `lower_spec`, `upper_spec`, `pay_eq`. |
| `Patricia/Main.lean` | The main theorem `main_theorem`: the optimum `(n - ρ)/3` and the ratios `(4 - 1/c)/3`, `6/5`, `52/45` and `7/6`. |
| `Patricia/Cubic.lean` | Cubic graphs: the minimum weight is `(n - ρ)/3` (`cubic_optimum_global`), and the ratios `approx_of_ratio`, `approx_maximal`, `approx_seven_sixths`. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Standalone challenge and its solution for the public theorem, compared by `lake comparator`. |
| `scripts/` | Lean and comparator checks and the declaration-graph extraction. |
| `prove2me/` | Generation and upload of the Prove2.me platform tree (`platform_main`). |

## Lean theorems and Comparator scope

| Paper | Lean (`Patricia`) | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:char` | `reduction_spec` | Yes (`Patricia.Public.reduction_spec`) |
| Theorems `thm:basic`, `thm:lower`, `thm:upper`, `thm:pay` | `F0_isEDS`, `border_weight`, `optimum_borderless`, `lower_spec`, `upper_spec`, `pay_eq` | No (proved in `Patricia/Cost.lean`) |
| Main theorem, items (1)-(4) | `main_theorem` | No (proved in `Patricia/Main.lean`) |
| Sections on cubic graphs and ratios | `cost_eq`, `cost_packing`, `exists_packing_le`, `cubic_optimum_global`, `pack_ge_iff`, `eds_of_packing`, `approx_of_ratio`, `maximal_card`, `approx_maximal`, `approx_seven_sixths`, `approx_fifty_two_forty_fifths` | No (proved in `Patricia/Cubic.lean`) |

The theorems of `Reduction` and `Cost` have no hypotheses; the theorems of `Cubic` assume the structure `Cubic R`.

## Prove2.me

The theorem `Patricia.reduction_spec` is prepared for Prove2.me. The tree `prove2me/platform_main` is generated from the Lean sources by `prove2me/generate.py` (workflow `.github/workflows/thm-main.yml`) and uploaded by `prove2me/upload.py`.

## Compiling the paper

From the `doc` folder: `pdflatex paper`, `bibtex paper`, `pdflatex paper`, `pdflatex paper`.

## License

Apache-2.0 (`LICENSE`).
