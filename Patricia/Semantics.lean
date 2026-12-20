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
