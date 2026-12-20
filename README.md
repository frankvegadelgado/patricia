# P = NP

Lean 4 formalization and manuscript (`doc/paper.tex`). Cubic monotone 1-in-3 SAT asks whether the variables of a formula, whose clauses consist of three distinct variables without negations and in which every variable occurs in exactly three clauses, can be assigned truth values so that exactly one variable is true in every clause. This problem is NP-complete (Schaefer 1978 for 1-in-3 SAT; Moore and Robson 2001 for the cubic restriction). If it is in P, then `P = NP` (Theorem `thm:main`).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves, what `comparator.json` checks, what is cited. |
| `formalization.yaml` | Machine-readable inventory. |
| `Patricia/Semantics.lean` | Clauses, formulas, cubic formulas, the language `cubicOneInThreeSat`, its encoding, the classes P, NP and NP-complete on bit strings. |
| `Patricia/SingleClause.lean` | The gadget for a single clause (Theorem `thm:gadget`). |
| `Patricia/CitedResults.lean` | The cited facts as hypotheses and Theorem `thm:main`. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Standalone challenge and its solution for the public theorem, compared by `lake comparator`. |
| `scripts/` | Lean and comparator checks and the declaration-graph extraction. |
| `prove2me/` | Generation and upload of the Prove2.me platform tree (`platform_main`). |

## Lean theorems and Comparator scope

| Paper | Lean (`Patricia`) | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:gadget` | `clauseGadget_iff`, `clauseGadget_complete` | Yes (`Patricia.Public.clauseGadget_iff`, `Patricia.Public.clauseGadget_complete`) |
| Theorem `thm:main` | `p_eq_np` | Yes (`Patricia.Public.p_eq_np`) |

## Cited results and hypotheses in Lean

`Patricia/CitedResults.lean` states the facts that are not proved in Lean as explicit hypotheses; no axioms are used.

- `SourceNPComplete`: cubic monotone 1-in-3 SAT is NP-complete (Schaefer 1978; Moore and Robson 2001, Section 3.1).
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
