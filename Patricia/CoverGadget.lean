module

public import Mathlib

@[expose] public section

/-!
# Minimum vertex cover with independence edges encodes MAX-CUT

A graph is given by an orientation of its edges: every edge `e` has a tail `tail e` and a head
`head e`. For every edge `e` there is a path `a e - b e - c e` of normal edges with weights
`1, 2, 1`. The vertex `a e` represents `¬ x (tail e)` and the vertex `c e` represents
`x (head e)`: an independence edge joins `a e` and `c f` whenever `tail e = head f`. Every vertex
that is incident to an edge has an incoming and an outgoing edge, so all the vertices that
represent the same variable are tied together.

A selection of cost at most `k` exists if and only if some partition has at least `3 |E| - k`
crossing edges.
-/

namespace Patricia

section CoverGadget

variable {V ι : Type} [Fintype ι]

/-- Feasible selections: the two normal edges of every path are covered, and exactly one of the
endpoints of every independence edge is selected. -/
structure GadgetFeasible (tail head : ι → V) (a b c : ι → Bool) : Prop where
  cover1 : ∀ e, a e = true ∨ b e = true
  cover2 : ∀ e, b e = true ∨ c e = true
  indep : ∀ e f, tail e = head f → a e ≠ c f

/-- The weights are `1, 2, 1` on the three vertices of every path. -/
def gadgetCost (a b c : ι → Bool) : ℕ :=
  ∑ e, ((a e).toNat + 2 * (b e).toNat + (c e).toNat)

/-- The number of edges whose endpoints are on the same side. -/
def eqCount (tail head : ι → V) (σ : V → Bool) : ℕ :=
  ∑ e, if σ (tail e) = σ (head e) then 1 else 0

/-- The number of edges that cross the cut. -/
def cutCount (tail head : ι → V) (σ : V → Bool) : ℕ :=
  ∑ e, if σ (tail e) = σ (head e) then 0 else 1

theorem eqCount_add_cutCount (tail head : ι → V) (σ : V → Bool) :
    eqCount tail head σ + cutCount tail head σ = Fintype.card ι := by
  unfold eqCount cutCount
  rw [← Finset.sum_add_distrib]
  have : ∀ e : ι, ((if σ (tail e) = σ (head e) then 1 else 0) +
      (if σ (tail e) = σ (head e) then 0 else 1)) = 1 := by
    intro e; split_ifs <;> simp
  simp [this]

/-- The literal vertices are consistent: from a feasible selection, a partition with
`a e = ¬ σ (tail e)` and `c e = σ (head e)`. -/
theorem gadget_partition (tail head : ι → V) (a b c : ι → Bool)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e)
    (hf : GadgetFeasible tail head a b c) :
    ∃ σ : V → Bool, (∀ e, a e = !σ (tail e)) ∧ (∀ e, c e = σ (head e)) := by
  classical
  let σ : V → Bool := fun u =>
    if h : ∃ e, tail e = u then !a h.choose else
      if h2 : ∃ f, head f = u then c h2.choose else false
  have ha : ∀ e, a e = !σ (tail e) := by
    intro e
    have h : ∃ e', tail e' = tail e := ⟨e, rfl⟩
    have hσ : σ (tail e) = !a h.choose := by simp only [σ, dif_pos h]
    obtain ⟨f, hf'⟩ := hin e
    have h1 := hf.indep e f hf'.symm
    have h2 := hf.indep h.choose f (h.choose_spec.trans hf'.symm)
    rw [hσ]
    cases hae : a e <;> cases hac : a h.choose <;> cases hcf : c f <;> simp_all
  refine ⟨σ, ha, fun f => ?_⟩
  obtain ⟨e, he⟩ := hout f
  have h1 := hf.indep e f he
  have h2 := ha e
  rw [he] at h2
  have h3 : σ (head f) = !a e := by rw [h2]; exact (Bool.not_not _).symm
  rw [h3]
  revert h1
  generalize a e = p
  generalize c f = q
  cases p <;> cases q <;> decide

/-- Every selection of cost at most `k` gives a partition with `2 |E| + eqCount ≤ k`. -/
theorem gadget_cost_lower (tail head : ι → V) (a b c : ι → Bool)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e)
    (hf : GadgetFeasible tail head a b c) :
    ∃ σ : V → Bool, 2 * Fintype.card ι + eqCount tail head σ ≤ gadgetCost a b c := by
  obtain ⟨σ, ha, hc⟩ := gadget_partition tail head a b c hin hout hf
  refine ⟨σ, ?_⟩
  have hsum : 2 * Fintype.card ι + eqCount tail head σ =
      ∑ e, (2 + if σ (tail e) = σ (head e) then 1 else 0) := by
    simp [eqCount, Finset.sum_add_distrib, mul_comm]
  rw [hsum, gadgetCost]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 := hf.cover1 e
  have h2 := hf.cover2 e
  rw [ha e] at h1 ⊢
  rw [hc e] at h2 ⊢
  cases hs : σ (tail e) <;> cases ht : σ (head e) <;> cases hb : b e <;> simp_all

/-- Every partition gives a feasible selection of cost `2 |E| + eqCount`. -/
theorem gadget_of_partition (tail head : ι → V) (σ : V → Bool) :
    ∃ a b c : ι → Bool, GadgetFeasible tail head a b c ∧
      gadgetCost a b c = 2 * Fintype.card ι + eqCount tail head σ := by
  refine ⟨fun e => !σ (tail e), fun e => !(!σ (tail e) && σ (head e)), fun e => σ (head e),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e; cases σ (tail e) <;> cases σ (head e) <;> simp
  · intro e; cases σ (tail e) <;> cases σ (head e) <;> simp
  · intro e f h
    rw [h]
    cases σ (head f) <;> simp
  · have hsum : 2 * Fintype.card ι + eqCount tail head σ =
        ∑ e, (2 + if σ (tail e) = σ (head e) then 1 else 0) := by
      simp [eqCount, Finset.sum_add_distrib, mul_comm]
    rw [hsum, gadgetCost]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases σ (tail e) <;> cases σ (head e) <;> simp

/-- A selection of cost at most `k` exists if and only if some partition has `2 |E|` plus the
number of uncut edges at most `k`. -/
theorem gadget_iff (tail head : ι → V)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e) (k : ℕ) :
    (∃ a b c : ι → Bool, GadgetFeasible tail head a b c ∧ gadgetCost a b c ≤ k) ↔
      ∃ σ : V → Bool, 2 * Fintype.card ι + eqCount tail head σ ≤ k := by
  constructor
  · rintro ⟨a, b, c, hf, hk⟩
    obtain ⟨σ, hσ⟩ := gadget_cost_lower tail head a b c hin hout hf
    exact ⟨σ, hσ.trans hk⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨a, b, c, hf, hc⟩ := gadget_of_partition tail head σ
    exact ⟨a, b, c, hf, hc ▸ hσ⟩

/-- A selection of cost at most `k` exists if and only if some partition has at least
`3 |E| - k` crossing edges. -/
theorem gadget_iff_cut (tail head : ι → V)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e) (k : ℕ) :
    (∃ a b c : ι → Bool, GadgetFeasible tail head a b c ∧ gadgetCost a b c ≤ k) ↔
      ∃ σ : V → Bool, 3 * Fintype.card ι ≤ k + cutCount tail head σ := by
  rw [gadget_iff tail head hin hout]
  refine exists_congr fun σ => ?_
  have := eqCount_add_cutCount tail head σ
  omega

end CoverGadget

end Patricia
