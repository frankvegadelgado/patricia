module

public import Mathlib

@[expose] public section

/-!
# Bipartite graphs with normal edges and independence edges

A bipartite graph has two kinds of edges. On a normal edge `uv` at least one endpoint is true
(`x u + x v ≥ 1`). On an independence edge `uv` exactly one endpoint is true (`x u + x v = 1`).
The linear program over the reals with `0 ≤ x ≤ 1` has an integral optimum: from every feasible
real point a feasible `0/1` point of no larger cost is obtained by rounding steps, and every step
makes at least one more coordinate integral.
-/

namespace Patricia

section Bipartite

variable {V : Type} [Fintype V]

/-- Feasible points of the linear program for normal edges `N` and independence edges `I`. -/
structure BipFeasible (N I : V → V → Prop) (x : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ x v
  le_one : ∀ v, x v ≤ 1
  normal : ∀ u v, N u v → 1 ≤ x u + x v
  indep : ∀ u v, I u v → x u + x v = 1

open Classical in
/-- The coordinates that are not integral. -/
noncomputable def frac (x : V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => 0 < x v ∧ x v < 1)

open Classical in
theorem mem_frac (x : V → ℝ) (v : V) : v ∈ frac x ↔ 0 < x v ∧ x v < 1 := by
  simp [frac]

/-- One rounding step: a feasible point with a non-integral coordinate is replaced by a feasible
point of no larger cost with fewer non-integral coordinates. -/
theorem bip_step (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x) (hF : (frac x).Nonempty) :
    ∃ x' : V → ℝ, BipFeasible N I x' ∧ ∑ v, w v * x' v ≤ ∑ v, w v * x v ∧
      (frac x').card < (frac x).card := by
  classical
  have hsum : ∀ s : ℝ, ∑ v ∈ frac x, w v * (if side v then s else -s) =
      s * ∑ v ∈ frac x, w v * (if side v then (1:ℝ) else -1) := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases side v <;> simp <;> ring
  obtain ⟨s, hs, hc⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∑ v ∈ frac x, w v * (if side v then s else -s) ≤ 0 := by
    by_cases h : ∑ v ∈ frac x, w v * (if side v then (1:ℝ) else -1) ≤ 0
    · exact ⟨1, Or.inl rfl, by rw [hsum]; linarith⟩
    · exact ⟨-1, Or.inr rfl, by rw [hsum]; linarith⟩
  let e : V → ℝ := fun v => if v ∈ frac x then (if side v then s else -s) else 0
  have he : ∀ v ∈ frac x, e v = 1 ∨ e v = -1 := by
    intro v hv
    simp only [e, hv, if_true]
    rcases hs with rfl | rfl <;> cases side v <;> simp
  have he0 : ∀ v, v ∉ frac x → e v = 0 := by
    intro v hv; simp [e, hv]
  let g : V → ℝ := fun v => if 0 < e v then 1 - x v else x v
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image (frac x) g hF
  have hgpos : ∀ v ∈ frac x, 0 < g v := by
    intro v hv
    have := (mem_frac x v).1 hv
    simp only [g]; split_ifs <;> linarith [this.1, this.2]
  set t := g v0 with ht
  have htpos : 0 < t := hgpos v0 hv0
  have hbounds : ∀ u ∈ frac x, 0 ≤ x u + t * e u ∧ x u + t * e u ≤ 1 := by
    intro u hu
    have hu' := (mem_frac x u).1 hu
    have hle : t ≤ g u := hmin u hu
    rcases he u hu with h1 | h1
    · have : g u = 1 - x u := by simp [g, h1]
      rw [h1]; constructor <;> nlinarith [hu'.1, hu'.2]
    · have : g u = x u := by simp [g, h1]
      rw [h1]; constructor <;> nlinarith [hu'.1, hu'.2]
  have hend : (0 : ℝ) = x v0 + t * e v0 ∨ x v0 + t * e v0 = 1 := by
    rcases he v0 hv0 with h1 | h1
    · right
      have : g v0 = 1 - x v0 := by simp [g, h1]
      rw [h1]; linarith
    · left
      have : g v0 = x v0 := by simp [g, h1]
      rw [h1]; linarith
  have key : ∀ a b : V, 1 ≤ x a + x b → a ∈ frac x → b ∉ frac x → x b = 1 := by
    intro a b hab ha hb'
    have ha' := (mem_frac x a).1 ha
    have hb0 := hx.nonneg b
    have hb1 := hx.le_one b
    have : ¬ (0 < x b ∧ x b < 1) := fun h => hb' ((mem_frac x b).2 h)
    by_contra hne
    have : x b = 0 := by
      by_contra h0
      exact this ⟨lt_of_le_of_ne hb0 (Ne.symm h0), lt_of_le_of_ne hb1 hne⟩
    linarith [ha'.2]
  have key2 : ∀ a b : V, x a + x b = 1 → a ∈ frac x → b ∉ frac x → False := by
    intro a b hab ha hb'
    have h := key a b (by linarith) ha hb'
    have := (mem_frac x a).1 ha
    linarith [this.1]
  refine ⟨fun v => x v + t * e v, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ frac x
    · exact (hbounds v hv).1
    · simp [he0 v hv, hx.nonneg v]
  · intro v
    by_cases hv : v ∈ frac x
    · exact (hbounds v hv).2
    · simp [he0 v hv, hx.le_one v]
  · intro u v huv
    have hn := hx.normal u v huv
    by_cases hu : u ∈ frac x <;> by_cases hv : v ∈ frac x
    · have hsd := hb u v (Or.inl huv)
      have : e u + e v = 0 := by
        simp only [e, hu, hv, if_true]
        cases hs1 : side u <;> cases hs2 : side v <;> simp_all
      nlinarith
    · have h1 := key u v hn hu hv
      have := (hbounds u hu).1
      simp only [he0 v hv, mul_zero, add_zero, h1]; linarith
    · have h1 := key v u (by linarith) hv hu
      have := (hbounds v hv).1
      simp only [he0 u hu, mul_zero, add_zero, h1]; linarith
    · simp [he0 u hu, he0 v hv, hn]
  · intro u v huv
    have hn := hx.indep u v huv
    by_cases hu : u ∈ frac x <;> by_cases hv : v ∈ frac x
    · have hsd := hb u v (Or.inr huv)
      have : e u + e v = 0 := by
        simp only [e, hu, hv, if_true]
        cases hs1 : side u <;> cases hs2 : side v <;> simp_all
      nlinarith
    · exact (key2 u v hn hu hv).elim
    · exact (key2 v u (by linarith) hv hu).elim
    · simp [he0 u hu, he0 v hv, hn]
  · have hcost : ∑ v, w v * (x v + t * e v) = ∑ v, w v * x v + t * ∑ v, w v * e v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have hE : ∑ v, w v * e v = ∑ v ∈ frac x, w v * (if side v then s else -s) := by
      rw [← Finset.sum_subset (Finset.subset_univ (frac x))]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp [e, hv]
      · intro v _ hv
        simp [he0 v hv]
    rw [hcost, hE]
    nlinarith
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨v0, hv0, ?_⟩
      rw [mem_frac]
      rintro ⟨h1, h2⟩
      rcases hend with h | h <;> linarith
    · intro v hv
      rw [mem_frac] at hv
      by_contra hn
      simp [he0 v hn] at hv
      exact hn ((mem_frac x v).2 hv)

/-- Rounding: a feasible real point is replaced by a feasible `0/1` point of no larger cost. -/
theorem bip_round (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w : V → ℝ) :
    ∀ (n : ℕ) (x : V → ℝ), BipFeasible N I x → (frac x).card = n →
      ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
        ∑ v, w v * (if y v then (1:ℝ) else 0) ≤ ∑ v, w v * x v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    by_cases hF : (frac x).Nonempty
    · obtain ⟨x', hx', hc, hlt⟩ := bip_step N I side hb w x hx hF
      obtain ⟨y, hy, hyc⟩ := ih _ (hn ▸ hlt) x' hx' rfl
      exact ⟨y, hy, hyc.trans hc⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      have hxy : ∀ v, (if decide (0 < x v) = true then (1:ℝ) else 0) = x v := by
        intro v
        have : ¬ (0 < x v ∧ x v < 1) := fun h => by
          have : v ∈ frac x := (mem_frac x v).2 h
          simp [hF] at this
        by_cases h0 : 0 < x v
        · have : x v = 1 := le_antisymm (hx.le_one v) (not_lt.1 fun h => this ⟨h0, h⟩)
          simp [this]
        · have : x v = 0 := le_antisymm (not_lt.1 h0) (hx.nonneg v)
          simp [this]
      have hfun : (fun v => if decide (0 < x v) = true then (1:ℝ) else 0) = x :=
        funext hxy
      refine ⟨fun v => decide (0 < x v), ?_, ?_⟩
      · rw [hfun]; exact hx
      · exact le_of_eq (Finset.sum_congr rfl fun v _ => by rw [hxy v])

/-- The linear program is integral: every feasible real point is dominated in cost by a feasible
`0/1` point. -/
theorem bipartite_lp_integral (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x) :
    ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
      ∑ v, w v * (if y v then (1:ℝ) else 0) ≤ ∑ v, w v * x v :=
  bip_round N I side hb w _ x hx rfl

/-- The optimum of the linear program is attained by a `0/1` point. -/
theorem bipartite_lp_optimal_integral (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x)
    (hopt : ∀ x' : V → ℝ, BipFeasible N I x' → ∑ v, w v * x v ≤ ∑ v, w v * x' v) :
    ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
      ∑ v, w v * (if y v then (1:ℝ) else 0) = ∑ v, w v * x v := by
  obtain ⟨y, hy, hc⟩ := bipartite_lp_integral N I side hb w x hx
  exact ⟨y, hy, le_antisymm hc (hopt _ hy)⟩

end Bipartite

end Patricia
