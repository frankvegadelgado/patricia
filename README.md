# P = NP

Lean 4 formalization and manuscript (`doc/paper.tex`). Exact Cut (some vertex set has exactly `k` edges leaving it) is NP-complete (reduction from MAX-CUT, Garey–Johnson–Stockmeyer 1976, in the paper). The instance of minimum-weight vertex cover with independence edges built from a graph is bipartite and has weight `2m + cut(S)` (Lemma `lem:gadget`). If Exact Cut reduces in polynomial time to this cover problem on bipartite graphs, and the bipartite problem is solvable in polynomial time, then `P = NP` (Theorem `thm:main`).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves, what `comparator.json` checks, what is cited. |
| `formalization.yaml` | Machine-readable inventory. |
| `Patricia/Semantics.lean` | Graphs, cuts, cover instances, the encodings as bit strings, the languages `exactCutLang` and `bipCoverLang`, and the classes P, NP and NP-complete on bit strings. |
| `Patricia/CitedResults.lean` | The cited facts as hypotheses and Theorem `thm:main`. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Standalone challenge and its solution for the public theorem, compared by `lake comparator`. |
| `scripts/` | Lean and comparator checks and the declaration-graph extraction. |
| `prove2me/` | Generation and upload of the Prove2.me platform tree (`platform_main`). |

## Lean theorems and Comparator scope

| Paper | Lean (`Patricia`) | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:main` | `p_eq_np` | Yes (`Patricia.Public.p_eq_np`) |

## Cited results and hypotheses in Lean

`Patricia/CitedResults.lean` states the facts that are not proved in Lean as explicit hypotheses; no axioms are used.

- `SourceNPComplete`: Exact Cut is NP-complete (Theorem `thm:source`, proved in the paper from MAX-CUT).
- `ReducesToBipCover`: Exact Cut reduces in polynomial time to the bipartite cover language.
- `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time decider is a polynomial-time decider.
- `PSubNP`: every language in P belongs to NP.
- `BipCoverInP`: minimum-weight vertex cover with independence edges on bipartite graphs is solvable in polynomial time.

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
