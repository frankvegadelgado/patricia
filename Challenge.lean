module

public import Mathlib

@[expose] public section

/-!
# The triangle graph of a graph, with one vertex for every edge

A graph on the vertices `V` is given by a relation `R`: `R u v` says that the edge `uv` is written
with `u` first; an edge is a pair `(u, v)` with `R u v`. The degree of `u` is the number of edges
at `u`.

The triangle graph `H(G)` has the vertices `inl x` (the vertices `x` of `G`) and `inr e` (a new
vertex `w_e` for every edge `e`). For every edge `e = (u, v)` its edges are

* `border e`: the edge `u - v`, of weight `M`;
* `lft e`: the edge `u - w_e`, of weight `1/deg v`;
* `rgt e`: the edge `w_e - v`, of weight `1/deg u`.

A set `F` of edges of `H(G)` is an edge dominating set if every edge of `H(G)` shares an endpoint
with an edge of `F`.
-/

namespace Patricia

variable {V : Type*}

/-- The edges of the graph: the pairs `(u, v)` with `R u v`. -/
abbrev Edge (R : V → V → Prop) := {p : V × V // R p.1 p.2}

/-- The number of edges at `u`. -/
def deg [Fintype V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (u : V) : ℕ :=
  (Finset.univ.filter (fun e : Edge R => e.1.1 = u ∨ e.1.2 = u)).card

/-- The edges of the triangle graph. -/
inductive HEdge (R : V → V → Prop) : Type _ where
  | border (e : Edge R) : HEdge R
  | lft (e : Edge R) : HEdge R
  | rgt (e : Edge R) : HEdge R

/-- The weight of an edge of the triangle graph, where `M` is the weight of the edges `border`. -/
def HEdge.weight [Fintype V] [DecidableEq V] {R : V → V → Prop} [DecidableRel R] (M : ℚ) :
    HEdge R → ℚ
  | .border _ => M
  | .lft e => 1 / (deg R e.1.2 : ℚ)
  | .rgt e => 1 / (deg R e.1.1 : ℚ)

/-- The endpoints of an edge of the triangle graph. -/
def HEdge.touches {R : V → V → Prop} : HEdge R → V ⊕ Edge R → Prop
  | .border e, x => x = Sum.inl e.1.1 ∨ x = Sum.inl e.1.2
  | .lft e, x => x = Sum.inl e.1.1 ∨ x = Sum.inr e
  | .rgt e, x => x = Sum.inr e ∨ x = Sum.inl e.1.2

/-- `F` is an edge dominating set: every edge shares an endpoint with an edge of `F`. -/
def IsEDS {R : V → V → Prop} (F : Finset (HEdge R)) : Prop :=
  ∀ h : HEdge R, ∃ f ∈ F, ∃ x, h.touches x ∧ f.touches x

/-- The vertices of the triangle graph that are endpoints of edges of `F`. -/
def covered {R : V → V → Prop} (F : Finset (HEdge R)) : Set (V ⊕ Edge R) :=
  {x | ∃ f ∈ F, f.touches x}

/-- The total weight of a set of edges. -/
def edsWeight [Fintype V] [DecidableEq V] {R : V → V → Prop} [DecidableRel R] (M : ℚ)
    (F : Finset (HEdge R)) : ℚ :=
  ∑ f ∈ F, f.weight M

end Patricia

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

theorem reduction_spec (F : Finset (HEdge R)) :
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

namespace Patricia.Public

theorem reduction_spec {V : Type*} {R : V → V → Prop} (F : Finset (HEdge R)) :
    (IsEDS F ↔
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inr e ∈ covered F) ∧
      (∀ e : Edge R, Sum.inr e ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F)) ∧
    (IsEDS F →
      (∀ e : Edge R, ¬ (Sum.inl e.1.1 ∉ covered F ∧ Sum.inl e.1.2 ∉ covered F)) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∉ covered F → HEdge.rgt e ∈ F) ∧
      (∀ e : Edge R, Sum.inl e.1.2 ∉ covered F → HEdge.lft e ∈ F)) :=
  Patricia.reduction_spec F

end Patricia.Public
