# P = NP — formalization notes

## Main result

Theorem `thm:main`: **if cubic monotone 1-in-3 SAT is in P, then `P = NP`.** Cubic monotone 1-in-3 SAT is the language of satisfiable formulas whose clauses consist of three distinct variables without negations, in which every variable occurs exactly three times, with exactly one true variable in every clause.

## Proof

`Patricia.p_eq_np` (Lean): the inclusion of P in NP is the hypothesis `PSubNP`. For the other inclusion, `SourceNPComplete` gives a polynomial-time many-one reduction `r` from a language `L` in NP to cubic monotone 1-in-3 SAT, and a polynomial-time decider `d` for it gives the decider `d ∘ r` for `L`, polynomial-time by `CompPolyTimeBool`.

## Proved in Lean vs. Comparator scope

`comparator.json` checks the public declarations `Patricia.Public.clauseGadget_iff`, `Patricia.Public.clauseGadget_complete` and `Patricia.Public.p_eq_np` (`Challenge.lean` imports only Mathlib and contains the definitions of `Patricia/Semantics.lean` and the statement and proof of `Patricia/CitedResults.lean`, and `Solution.lean` proves the same statement from those modules).

| Paper | Declaration | Checked by `comparator.json` |
|---|---|---|
| Theorem `thm:gadget` | `clauseGadget_iff`, `clauseGadget_complete` | Yes (`Patricia.Public.clauseGadget_iff`, `Patricia.Public.clauseGadget_complete`) |
| Theorem `thm:main` | `p_eq_np` | Yes (`Patricia.Public.p_eq_np`) |

`Patricia.clauseGadget_iff`: for Booleans `v1 v2 v3`, the clauses `(¬x ∨ ¬y ∨ ¬z)`, `(¬v1 ∨ ¬v2)`, `(¬v1 ∨ v3)`, `(¬v2 ∨ v3)` with `x = ¬v1 ∧ ¬v2`, `y = ¬v1 ∧ v3`, `z = ¬v2 ∧ v3` hold exactly when exactly one of `x, y, z` is true; `Patricia.clauseGadget_complete` realises each such triple.

## Hypotheses

- **Cited, stated as a hypothesis in Lean (`Patricia/CitedResults.lean`):** NP-completeness of cubic monotone 1-in-3 SAT (`SourceNPComplete`; Schaefer 1978; Moore and Robson 2001, Section 3.1).
- **Stated as hypotheses in Lean:** the composition of a polynomial-time map with a polynomial-time decider is a polynomial-time decider (`CompPolyTimeBool`), and every language in P is in NP (`PSubNP`).
- **Not formalized:** the running time of any Turing machine.

## Toolchain

Lean `v4.33.1` with the Mathlib revision fixed in `lakefile.toml`.
