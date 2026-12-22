-- Generated from the patricia repository: definitions
import Mathlib

section Bundle_Semantics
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

end Bundle_Semantics
