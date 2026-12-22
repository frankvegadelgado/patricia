module

public import Patricia.Semantics

@[expose] public section

/-!
# The edge dominating sets of the triangle graph

`reduction_spec`: a set `F` of edges of the triangle graph is an edge dominating set exactly when
the set of endpoints of `F` contains an endpoint of every edge `u - v`, of every edge `u - w_e`
and of every edge `w_e - v`; and then the vertices of `G` that are not endpoints of `F` form an
independent set, and for an edge `e = (u, v)` the edge `w_e - v` is in `F` when `u` is not an
endpoint of `F`, and the edge `u - w_e` is in `F` when `v` is not an endpoint of `F`.
-/

namespace Patricia

variable {V : Type*} {R : V → V → Prop}

theorem isEDS_iff (F : Finset (HEdge R)) :
    IsEDS F ↔
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inr e ∈ covered F) ∧
      (∀ e : Edge R, Sum.inr e ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F) := by
  constructor
  · intro hF
    refine ⟨?_, ?_, ?_⟩
    · intro e
      obtain ⟨f, hf, x, hx, hfx⟩ := hF (HEdge.border e)
      rcases hx with rfl | rfl
      · exact Or.inl ⟨f, hf, hfx⟩
      · exact Or.inr ⟨f, hf, hfx⟩
    · intro e
      obtain ⟨f, hf, x, hx, hfx⟩ := hF (HEdge.lft e)
      rcases hx with rfl | rfl
      · exact Or.inl ⟨f, hf, hfx⟩
      · exact Or.inr ⟨f, hf, hfx⟩
    · intro e
      obtain ⟨f, hf, x, hx, hfx⟩ := hF (HEdge.rgt e)
      rcases hx with rfl | rfl
      · exact Or.inl ⟨f, hf, hfx⟩
      · exact Or.inr ⟨f, hf, hfx⟩
  · rintro ⟨h1, h2, h3⟩ h
    cases h with
    | border e =>
      rcases h1 e with ⟨f, hf, hfx⟩ | ⟨f, hf, hfx⟩
      · exact ⟨f, hf, _, Or.inl rfl, hfx⟩
      · exact ⟨f, hf, _, Or.inr rfl, hfx⟩
    | lft e =>
      rcases h2 e with ⟨f, hf, hfx⟩ | ⟨f, hf, hfx⟩
      · exact ⟨f, hf, _, Or.inl rfl, hfx⟩
      · exact ⟨f, hf, _, Or.inr rfl, hfx⟩
    | rgt e =>
      rcases h3 e with ⟨f, hf, hfx⟩ | ⟨f, hf, hfx⟩
      · exact ⟨f, hf, _, Or.inl rfl, hfx⟩
      · exact ⟨f, hf, _, Or.inr rfl, hfx⟩

theorem free_spec {F : Finset (HEdge R)} (hF : IsEDS F) :
    (∀ e : Edge R, ¬ (Sum.inl e.1.1 ∉ covered F ∧ Sum.inl e.1.2 ∉ covered F)) ∧
    (∀ e : Edge R, Sum.inl e.1.1 ∉ covered F → HEdge.rgt e ∈ F) ∧
    (∀ e : Edge R, Sum.inl e.1.2 ∉ covered F → HEdge.lft e ∈ F) := by
  obtain ⟨h1, h2, h3⟩ := (isEDS_iff F).1 hF
  refine ⟨?_, ?_, ?_⟩
  · rintro e ⟨ha, hb⟩
    exact (h1 e).elim ha hb
  · intro e hu
    have hr : Sum.inr e ∈ covered F := (h2 e).resolve_left hu
    obtain ⟨f, hf, hft⟩ := hr
    cases f with
    | border e' => simp [HEdge.touches] at hft
    | lft e' =>
      simp only [HEdge.touches, reduceCtorEq, Sum.inr.injEq, false_or] at hft
      subst hft
      exact absurd ⟨_, hf, Or.inl rfl⟩ hu
    | rgt e' =>
      simp only [HEdge.touches, reduceCtorEq, Sum.inr.injEq, or_false] at hft
      subst hft
      exact hf
  · intro e hv
    have hr : Sum.inr e ∈ covered F := (h3 e).resolve_right hv
    obtain ⟨f, hf, hft⟩ := hr
    cases f with
    | border e' => simp [HEdge.touches] at hft
    | lft e' =>
      simp only [HEdge.touches, reduceCtorEq, Sum.inr.injEq, false_or] at hft
      subst hft
      exact hf
    | rgt e' =>
      simp only [HEdge.touches, reduceCtorEq, Sum.inr.injEq, or_false] at hft
      subst hft
      exact absurd ⟨_, hf, Or.inr rfl⟩ hv

theorem reduction_spec {V : Type*} {R : V → V → Prop} (F : Finset (HEdge R)) :
    (IsEDS F ↔
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inr e ∈ covered F) ∧
      (∀ e : Edge R, Sum.inr e ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F)) ∧
    (IsEDS F →
      (∀ e : Edge R, ¬ (Sum.inl e.1.1 ∉ covered F ∧ Sum.inl e.1.2 ∉ covered F)) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∉ covered F → HEdge.rgt e ∈ F) ∧
      (∀ e : Edge R, Sum.inl e.1.2 ∉ covered F → HEdge.lft e ∈ F)) :=
  ⟨isEDS_iff F, free_spec⟩

end Patricia
