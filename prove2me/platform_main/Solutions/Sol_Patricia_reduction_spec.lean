-- Generated from the patricia repository: solution
import Mathlib
import Definitions.Def_Patricia_Cited_Defs

section Inline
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

end Patricia

end Inline

open Patricia in
theorem solution {V : Type*} {R : V → V → Prop} (F : Finset (HEdge R)) :
    (IsEDS F ↔
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inr e ∈ covered F) ∧
      (∀ e : Edge R, Sum.inr e ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F)) ∧
    (IsEDS F →
      (∀ e : Edge R, ¬ (Sum.inl e.1.1 ∉ covered F ∧ Sum.inl e.1.2 ∉ covered F)) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∉ covered F → HEdge.rgt e ∈ F) ∧
      (∀ e : Edge R, Sum.inl e.1.2 ∉ covered F → HEdge.lft e ∈ F)) :=
  ⟨isEDS_iff F, fun hF => free_spec hF⟩
