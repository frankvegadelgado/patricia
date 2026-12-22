module

public import Patricia

public section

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
