module

public import Mathlib

@[expose] public section

/-!
# Cubic exact-count SAT languages and their encoding

A clause is a list of variables, every variable is a bit string, and a clause is satisfied when
exactly `k` of its variables are true. A formula is cubic when every variable that occurs in it
occurs exactly three times. `cubicLang n k` is the language of the satisfiable cubic formulas
whose clauses consist of `n` distinct variables. `cubicOneInThreeSat` is `cubicLang 3 1`.
-/

namespace Patricia

/-- Variable identifiers are finite bit strings. -/
abbrev Variable := List Bool

/-- A clause is a list of variables; all literals are positive. -/
abbrev Clause := List Variable

abbrev Formula := List Clause

/-- A clause consists of exactly `n` distinct variables. -/
def Clause.WellFormed (n : ℕ) (clause : Clause) : Prop :=
  clause.length = n ∧ clause.Nodup

/-- The number of true variables of a clause under an assignment. -/
def Clause.trueCount (assignment : Variable → Bool) (clause : Clause) : ℕ :=
  clause.countP assignment

/-- Every clause has exactly `k` true variables. -/
def Formula.Satisfiable (k : ℕ) (formula : Formula) : Prop :=
  ∃ assignment : Variable → Bool, ∀ clause ∈ formula, clause.trueCount assignment = k

/-- A variable is a sequence of pairs `1 b` for its bits followed by a terminating `0`. -/
def encodeVar (var : Variable) : List Bool :=
  var.flatMap (fun bit => [true, bit]) ++ [false]

/-- Consecutive groups of encoded variables form the clauses. -/
def encodeFormula (formula : Formula) : List Bool :=
  (formula.flatten).flatMap encodeVar

/-- Every variable occurring in the formula occurs exactly three times. -/
def Formula.Cubic (formula : Formula) : Prop :=
  ∀ v ∈ formula.flatten, formula.flatten.count v = 3

/-- Satisfiable cubic formulas of clauses with `n` distinct variables and exactly `k` true
variables. -/
def cubicLang (n k : ℕ) : Set (List Bool) :=
  {bits | ∃ formula : Formula, encodeFormula formula = bits ∧
    (∀ clause ∈ formula, clause.WellFormed n) ∧ formula.Cubic ∧ formula.Satisfiable k}

/-- Cubic monotone 1-in-3 SAT: three distinct variables per clause, every variable in exactly
three clauses, exactly one true variable per clause. -/
def cubicOneInThreeSat : Set (List Bool) := cubicLang 3 1

/-! ### Complexity classes on bit strings -/

abbrev Bits := List Bool

def bitStringEncoding : Bits → List Bool := id

def boolEncoding : Bool → List Bool := fun bit => [bit]

def InP (language : Set Bits) : Prop :=
  ∃ decide : Bits → Bool, (∀ input, decide input = true ↔ input ∈ language) ∧
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding decide)

def pairBits (input witness : Bits) : Bits :=
  input.flatMap (fun bit => [true, bit]) ++ [false] ++ witness

def InNP (language : Set Bits) : Prop :=
  ∃ (verifier : Set Bits) (bound : Polynomial ℕ), InP verifier ∧
    ∀ input, input ∈ language ↔
      ∃ witness : Bits, witness.length ≤ bound.eval input.length ∧ pairBits input witness ∈ verifier

def PolyTimeManyOneReduces (source target : Set Bits) : Prop :=
  ∃ reduce : Bits → Bits, (∀ input, input ∈ source ↔ reduce input ∈ target) ∧
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding reduce)

def NPComplete (language : Set Bits) : Prop :=
  InNP language ∧ ∀ source : Set Bits, InNP source → PolyTimeManyOneReduces source language

end Patricia

/-!
# The gadget for a single clause

For a clause `(x ∨ y ∨ z)` of cubic monotone 1-in-3 SAT, that is, exactly one of `x`, `y`, `z`
is true, the variables `v₁ v₂ v₃` define
`x = ¬v₁ ∧ ¬v₂`, `y = ¬v₁ ∧ v₃`, `z = ¬v₂ ∧ v₃`
and the constraints are `(¬x ∨ ¬y ∨ ¬z)`, `(¬v₁ ∨ ¬v₂)`, `(¬v₁ ∨ v₃)`, `(¬v₂ ∨ v₃)`.

## Remaining step

These theorems treat one clause. Every variable of cubic monotone 1-in-3 SAT occurs in exactly
three clauses, so it receives one gadget per occurrence. The remaining step is to guarantee, in
polynomial time, that the three gadgets of each variable assign it the same value. A construction
that guarantees this, with Horn constraints, reduces cubic monotone 1-in-3 SAT to Horn-SAT. Horn-SAT
is in P, and `Patricia.p_eq_np` then gives P = NP.
-/

namespace Patricia

/-- The number of true values among three Booleans. -/
def count3 (a b c : Bool) : ℕ := a.toNat + b.toNat + c.toNat

/-- `x = ¬v₁ ∧ ¬v₂`. -/
def gx (v1 v2 : Bool) : Bool := !v1 && !v2

/-- `y = ¬v₁ ∧ v₃`. -/
def gy (v1 v3 : Bool) : Bool := !v1 && v3

/-- `z = ¬v₂ ∧ v₃`. -/
def gz (v2 v3 : Bool) : Bool := !v2 && v3

/-- The clauses `(¬x ∨ ¬y ∨ ¬z)`, `(¬v₁ ∨ ¬v₂)`, `(¬v₁ ∨ v₃)` and `(¬v₂ ∨ v₃)`. -/
def clauseGadget (v1 v2 v3 : Bool) : Bool :=
  (!gx v1 v2 || !gy v1 v3 || !gz v2 v3) && (!v1 || !v2) && (!v1 || v3) && (!v2 || v3)

/-- The gadget is satisfied exactly when exactly one of `x`, `y`, `z` is true. -/
theorem clauseGadget_iff (v1 v2 v3 : Bool) :
    clauseGadget v1 v2 v3 = true ↔ count3 (gx v1 v2) (gy v1 v3) (gz v2 v3) = 1 := by
  revert v1 v2 v3; decide

/-- Every value of `(x, y, z)` with exactly one true is realised by a satisfying assignment of
the gadget. -/
theorem clauseGadget_complete (a b c : Bool) (h : count3 a b c = 1) :
    ∃ v1 v2 v3 : Bool, clauseGadget v1 v2 v3 = true ∧
      gx v1 v2 = a ∧ gy v1 v3 = b ∧ gz v2 v3 = c := by
  revert a b c; decide

end Patricia

/-!
# Cited results and the main theorem

Polynomial running time is not modelled, so the facts about Turing machines enter as explicit
hypotheses. Nothing is assumed as an axiom.

* `SourceNPComplete`: cubic monotone 1-in-3 SAT is NP-complete (Schaefer 1978 for 1-in-3 SAT;
  Moore and Robson 2001 for the cubic restriction).
* `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time
  decider is a polynomial-time decider.
* `PSubNP`: every language in P belongs to NP.
-/

namespace Patricia

/-- Cubic monotone 1-in-3 SAT is NP-complete (Schaefer 1978; Moore and Robson 2001). -/
def SourceNPComplete : Prop := NPComplete cubicOneInThreeSat

/-- Composition of a polynomial-time map with a polynomial-time decider. -/
def CompPolyTimeBool : Prop :=
  ∀ (f : Bits → Bits) (g : Bits → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding (g ∘ f))

/-- Every language in P is in NP. -/
def PSubNP : Prop := ∀ language : Set Bits, InP language → InNP language

/-- If cubic monotone 1-in-3 SAT is NP-complete and in P, then P = NP. -/
theorem p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP)
    (hNPC : SourceNPComplete) (hP : InP cubicOneInThreeSat) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} := by
  ext L
  constructor
  · exact hsub L
  · intro hL
    obtain ⟨r, hr, hrp⟩ := hNPC.2 L hL
    obtain ⟨d, hd, hdp⟩ := hP
    refine ⟨d ∘ r, fun i => ?_, hc r d hrp hdp⟩
    exact ((hd (r i)).trans (hr i).symm)

end Patricia

namespace Patricia.Public

theorem clauseGadget_iff (v1 v2 v3 : Bool) :
    clauseGadget v1 v2 v3 = true ↔ count3 (gx v1 v2) (gy v1 v3) (gz v2 v3) = 1 :=
  Patricia.clauseGadget_iff v1 v2 v3

theorem clauseGadget_complete (a b c : Bool) (h : count3 a b c = 1) :
    ∃ v1 v2 v3 : Bool, clauseGadget v1 v2 v3 = true ∧
      gx v1 v2 = a ∧ gy v1 v3 = b ∧ gz v2 v3 = c :=
  Patricia.clauseGadget_complete a b c h

theorem p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP)
    (hNPC : SourceNPComplete) (hP : InP cubicOneInThreeSat) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} :=
  Patricia.p_eq_np hc hsub hNPC hP

end Patricia.Public
