module

public import Mathlib

@[expose] public section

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
