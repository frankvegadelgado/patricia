module

public import Patricia.Semantics
public import Patricia.Reduction

@[expose] public section

/-!
# The weight of the edge dominating sets of the triangle graph

Write `Adj u v` for `R u v ∨ R v u`. For a set `I` of vertices of `G` let

* `pay I` be the sum of `1/deg u` over the edges `e = (u, v)` with `u ∈ I`, plus the sum of
  `1/deg v` over the edges `e = (u, v)` with `v ∈ I`;
* `rest I` be the set of vertices `u` of positive degree with `u ∉ I` and no `y ∈ I` with `Adj u y`;
* `c0 u = 1 / (max of deg y over the y with Adj u y)`;
* `cost I = pay I + ∑_{u ∈ rest I} c0 u`.

* `lower_spec`: an edge dominating set without edges `border` has weight at least `cost I` for an
  independent set `I` of vertices of `G` (the vertices that are not endpoints of it).
* `upper_spec`: for every independent set `I` there is an edge dominating set without edges
  `border` of weight at most `cost I`.
* `pay_eq`: for a graph without loops, `pay I` is the number of vertices of `I` of positive degree.
* `F0_isEDS`, `optimum_borderless`: the edges `lft` and `rgt` form an edge dominating set, and if
  `M` is larger than its weight, an edge dominating set of at most that weight has no edge `border`.
-/

namespace Patricia

open scoped Classical

section Cost

variable {V : Type*} {R : V → V → Prop} [Fintype V] [DecidableEq V] [DecidableRel R]

/-- Adjacency of two vertices of `G`. -/
def Adj (R : V → V → Prop) (u v : V) : Prop := R u v ∨ R v u

/-- The vertex of `G` at the other end of the edge of `G` that an edge `lft` or `rgt` is on. -/
def HEdge.partner : HEdge R → V
  | .border e => e.1.1
  | .lft e => e.1.2
  | .rgt e => e.1.1

/-- The vertex of `G` that an edge `lft` or `rgt` is attached to. -/
def HEdge.tgt : HEdge R → V
  | .border e => e.1.1
  | .lft e => e.1.1
  | .rgt e => e.1.2

/-- Edges of `H(G)` that are not `border`. -/
def HEdge.IsBorder : HEdge R → Prop
  | .border _ => True
  | _ => False

theorem weight_nonneg {M : ℚ} (hM : 0 ≤ M) (f : HEdge R) : 0 ≤ f.weight M := by
  cases f <;> simp [HEdge.weight, hM]

theorem weight_eq {M : ℚ} {f : HEdge R} (hf : ¬ f.IsBorder) :
    f.weight M = 1 / (deg R f.partner : ℚ) := by
  cases f <;> simp_all [HEdge.weight, HEdge.partner, HEdge.IsBorder]

theorem adj_tgt {f : HEdge R} (hf : ¬ f.IsBorder) : Adj R f.tgt f.partner := by
  cases f with
  | border e => exact absurd trivial hf
  | lft e => exact Or.inl e.2
  | rgt e => exact Or.inr e.2

theorem deg_pos_of_adj {a b : V} (h : Adj R a b) : 0 < deg R a := by
  unfold deg
  rcases h with h | h
  · exact Finset.card_pos.2 ⟨⟨(a, b), h⟩, by simp⟩
  · exact Finset.card_pos.2 ⟨⟨(b, a), h⟩, by simp⟩

theorem sum_le_weight {α : Type*} {M : ℚ} (hM : 0 ≤ M) {F : Finset (HEdge R)}
    (τ : HEdge R → α) (s : Finset α) (w : α → ℚ)
    (hw : ∀ x ∈ s, ∃ f ∈ F, τ f = x ∧ w x ≤ f.weight M) :
    ∑ x ∈ s, w x ≤ edsWeight M F := by
  have h1 : ∀ x ∈ s, w x ≤ ∑ f ∈ F.filter (fun f => τ f = x), f.weight M := by
    intro x hx
    obtain ⟨f, hf, hτ, hle⟩ := hw x hx
    refine le_trans hle ?_
    exact Finset.single_le_sum (f := fun f : HEdge R => f.weight M)
      (fun f _ => weight_nonneg hM f) (Finset.mem_filter.2 ⟨hf, hτ⟩)
  calc ∑ x ∈ s, w x ≤ ∑ x ∈ s, ∑ f ∈ F.filter (fun f => τ f = x), f.weight M :=
        Finset.sum_le_sum h1
    _ = ∑ x ∈ s, ∑ f ∈ (F.filter (fun f => τ f ∈ s)).filter (fun f => τ f = x), f.weight M := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        congr 1
        ext f
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    _ = ∑ f ∈ F.filter (fun f => τ f ∈ s), f.weight M :=
        Finset.sum_fiberwise_of_maps_to (s := F.filter (fun f => τ f ∈ s)) (t := s) (g := τ)
          (fun f hf => (Finset.mem_filter.1 hf).2) (fun f : HEdge R => f.weight M)
    _ ≤ edsWeight M F :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun f _ _ => weight_nonneg hM f)

theorem sum_image_le {α β : Type*} (s : Finset α) (g : α → β) (f : β → ℚ)
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  rw [Finset.sum_comp (f := f) (g := g)]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  have : 1 ≤ (s.filter (fun x => g x = g a)).card :=
    Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  rw [nsmul_eq_mul]
  have h1 : (1 : ℚ) ≤ ((s.filter (fun x => g x = g a)).card : ℚ) := by exact_mod_cast this
  nlinarith [mul_le_mul_of_nonneg_right h1 (hf (g a))]

/-- The largest degree of a vertex adjacent to `u`. -/
noncomputable def nbrMax (R : V → V → Prop) [DecidableRel R] (u : V) : ℕ :=
  (Finset.univ.filter (fun y => Adj R u y)).sup (deg R)

/-- The weight of the cheapest edge `lft` or `rgt` attached to `u`. -/
noncomputable def c0 (R : V → V → Prop) [DecidableRel R] (u : V) : ℚ := 1 / (nbrMax R u : ℚ)

/-- What the vertices of `I` pay. -/
noncomputable def pay (R : V → V → Prop) [DecidableRel R] (I : Finset V) : ℚ :=
  (∑ e ∈ Finset.univ.filter (fun e : Edge R => e.1.1 ∈ I), 1 / (deg R e.1.1 : ℚ)) +
    ∑ e ∈ Finset.univ.filter (fun e : Edge R => e.1.2 ∈ I), 1 / (deg R e.1.2 : ℚ)

/-- The vertices that are covered by neither the payments of `I` nor `I`. -/
noncomputable def rest (R : V → V → Prop) [DecidableRel R] (I : Finset V) : Finset V :=
  Finset.univ.filter (fun u => 0 < deg R u ∧ u ∉ I ∧ ∀ y ∈ I, ¬ Adj R u y)

noncomputable def cost (R : V → V → Prop) [DecidableRel R] (I : Finset V) : ℚ :=
  pay R I + ∑ u ∈ rest R I, c0 R u

theorem c0_le {u a : V} (h : Adj R u a) : c0 R u ≤ 1 / (deg R a : ℚ) := by
  have hp : (0 : ℚ) < deg R a := by exact_mod_cast deg_pos_of_adj (a := a) (b := u) (Or.symm h)
  have : deg R a ≤ nbrMax R u :=
    Finset.le_sup (f := deg R) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  exact one_div_le_one_div_of_le hp (by exact_mod_cast this)

theorem lower_spec {M : ℚ} (hM : 0 ≤ M) {F : Finset (HEdge R)} (hF : IsEDS F)
    (hb : ∀ e, HEdge.border e ∉ F) :
    ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) ∧ cost R I ≤ edsWeight M F := by
  set I : Finset V := Finset.univ.filter (fun x => Sum.inl x ∉ covered F) with hIdef
  have hmem : ∀ x, x ∈ I ↔ Sum.inl x ∉ covered F := by simp [hIdef]
  obtain ⟨h1, h2, h3⟩ := (reduction_spec F).2 hF
  refine ⟨I, ?_, ?_⟩
  · intro x hx y hy hxy
    exact h1 ⟨(x, y), hxy⟩ ⟨(hmem x).1 hx, (hmem y).1 hy⟩
  · let A : Finset (Edge R) := Finset.univ.filter (fun e => e.1.1 ∈ I)
    let B : Finset (Edge R) := Finset.univ.filter (fun e => e.1.2 ∈ I)
    let C : Finset V := rest R I
    let τ : HEdge R → (Edge R ⊕ Edge R) ⊕ V := fun f =>
      if f.partner ∈ I then
        (match f with
          | .rgt e => Sum.inl (Sum.inl e)
          | .lft e => Sum.inl (Sum.inr e)
          | .border e => Sum.inl (Sum.inl e))
      else Sum.inr f.tgt
    let w : (Edge R ⊕ Edge R) ⊕ V → ℚ :=
      Sum.elim (Sum.elim (fun e => 1 / (deg R e.1.1 : ℚ)) (fun e => 1 / (deg R e.1.2 : ℚ)))
        (c0 R)
    have key := sum_le_weight (M := M) hM (F := F) τ ((A.disjSum B).disjSum C) w ?_
    · have hs : ∑ x ∈ (A.disjSum B).disjSum C, w x = cost R I := by
        rw [Finset.sum_disjSum, Finset.sum_disjSum]
        simp [w, cost, pay, A, B, C, Sum.elim]
      rw [hs] at key
      exact key
    · intro x hx
      rcases x with (e | e) | u
      · have he : e.1.1 ∈ I := by simpa [A] using hx
        refine ⟨HEdge.rgt e, h2 e ((hmem _).1 he), ?_, ?_⟩
        · simp [τ, HEdge.partner, he]
        · simp [w, HEdge.weight]
      · have he : e.1.2 ∈ I := by simpa [B] using hx
        refine ⟨HEdge.lft e, h3 e ((hmem _).1 he), ?_, ?_⟩
        · simp [τ, HEdge.partner, he]
        · simp [w, HEdge.weight]
      · have hu : u ∈ rest R I := by simpa [C] using hx
        simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨hdeg, huI, hnb⟩ := hu
        have hcov : Sum.inl u ∈ covered F := by
          by_contra hc
          exact huI ((hmem u).2 hc)
        obtain ⟨f, hf, hft⟩ := hcov
        have hnbf : ¬ f.IsBorder := by
          intro hbd
          cases f with
          | border e => exact hb e hf
          | lft e => exact hbd
          | rgt e => exact hbd
        have htgt : f.tgt = u := by
          cases f with
          | border e => exact absurd trivial hnbf
          | lft e =>
            simp only [HEdge.touches, Sum.inl.injEq, reduceCtorEq, or_false] at hft
            simpa [HEdge.tgt] using hft.symm
          | rgt e =>
            simp only [HEdge.touches, Sum.inl.injEq, reduceCtorEq, false_or] at hft
            simpa [HEdge.tgt] using hft.symm
        have hadj : Adj R u f.partner := htgt ▸ adj_tgt hnbf
        have hpI : f.partner ∉ I := fun hp => hnb _ hp hadj
        refine ⟨f, hf, ?_, ?_⟩
        · simp [τ, hpI, htgt]
        · rw [weight_eq hnbf]
          exact c0_le hadj

theorem sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℚ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg (fun a _ => hf a)
  linarith

theorem cover_exists {M : ℚ} {u : V} (hu : 0 < deg R u) :
    ∃ f : HEdge R, ¬ f.IsBorder ∧ f.touches (Sum.inl u) ∧ f.weight M = c0 R u := by
  have hne : (Finset.univ.filter (fun y => Adj R u y)).Nonempty := by
    unfold deg at hu
    obtain ⟨e, he⟩ := Finset.card_pos.1 hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with h | h
    · exact ⟨e.1.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (h ▸ e.2)⟩⟩
    · exact ⟨e.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (h ▸ e.2)⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ (deg R) hne
  have hnm : nbrMax R u = deg R y :=
    le_antisymm (Finset.sup_le (fun z hz => hmax z hz)) (Finset.le_sup (f := deg R) hy)
  have hadj : Adj R u y := (Finset.mem_filter.1 hy).2
  rcases hadj with h | h
  · exact ⟨HEdge.lft ⟨(u, y), h⟩, by simp [HEdge.IsBorder], Or.inl rfl,
      by simp [HEdge.weight, c0, hnm]⟩
  · exact ⟨HEdge.rgt ⟨(y, u), h⟩, by simp [HEdge.IsBorder], Or.inr rfl,
      by simp [HEdge.weight, c0, hnm]⟩

theorem upper_spec {M : ℚ} (hM : 0 ≤ M) (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧ edsWeight M F ≤ cost R I := by
  have hc : ∀ u ∈ rest R I, ∃ f : HEdge R, ¬ f.IsBorder ∧ f.touches (Sum.inl u) ∧
      f.weight M = c0 R u :=
    fun u hu => cover_exists (Finset.mem_filter.1 hu).2.1
  choose g hg using hc
  let A : Finset (Edge R) := Finset.univ.filter (fun e => e.1.1 ∈ I)
  let B : Finset (Edge R) := Finset.univ.filter (fun e => e.1.2 ∈ I)
  let FA : Finset (HEdge R) := A.image HEdge.rgt
  let FB : Finset (HEdge R) := B.image HEdge.lft
  let FC : Finset (HEdge R) := (rest R I).attach.image (fun u => g u.1 u.2)
  have hFA : ∀ e : Edge R, e.1.1 ∈ I → HEdge.rgt e ∈ FA ∪ FB ∪ FC := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_image, FA, A, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inl ⟨e, he, rfl⟩)
  have hFB : ∀ e : Edge R, e.1.2 ∈ I → HEdge.lft e ∈ FA ∪ FB ∪ FC := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_image, FB, B, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inr ⟨e, he, rfl⟩)
  have hFC : ∀ u (hu : u ∈ rest R I), g u hu ∈ FA ∪ FB ∪ FC := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_image, FC, Finset.mem_attach, true_and]
    exact Or.inr ⟨⟨u, hu⟩, rfl⟩
  have covU : ∀ u, 0 < deg R u → u ∉ I → ∃ f ∈ FA ∪ FB ∪ FC, f.touches (Sum.inl u) := by
    intro u hdeg huI
    by_cases hn : ∃ y ∈ I, Adj R u y
    · obtain ⟨y, hy, hadj⟩ := hn
      rcases hadj with h | h
      · exact ⟨HEdge.lft ⟨(u, y), h⟩, hFB ⟨(u, y), h⟩ hy, Or.inl rfl⟩
      · exact ⟨HEdge.rgt ⟨(y, u), h⟩, hFA ⟨(y, u), h⟩ hy, Or.inr rfl⟩
    · push Not at hn
      have hu' : u ∈ rest R I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hdeg, huI, hn⟩
      exact ⟨g u hu', hFC u hu', (hg u hu').2.1⟩
  refine ⟨FA ∪ FB ∪ FC, ?_, ?_, ?_⟩
  · intro h
    cases h with
    | border e =>
      by_cases h1 : e.1.1 ∈ I
      · have h2 : e.1.2 ∉ I := fun h2 => hI _ h1 _ h2 e.2
        obtain ⟨f, hf, hft⟩ := covU e.1.2 (deg_pos_of_adj (Or.inr e.2)) h2
        exact ⟨f, hf, _, Or.inr rfl, hft⟩
      · obtain ⟨f, hf, hft⟩ := covU e.1.1 (deg_pos_of_adj (Or.inl e.2)) h1
        exact ⟨f, hf, _, Or.inl rfl, hft⟩
    | lft e =>
      by_cases h1 : e.1.1 ∈ I
      · exact ⟨HEdge.rgt e, hFA e h1, Sum.inr e, Or.inr rfl, Or.inl rfl⟩
      · obtain ⟨f, hf, hft⟩ := covU e.1.1 (deg_pos_of_adj (Or.inl e.2)) h1
        exact ⟨f, hf, _, Or.inl rfl, hft⟩
    | rgt e =>
      by_cases h2 : e.1.2 ∈ I
      · exact ⟨HEdge.lft e, hFB e h2, Sum.inr e, Or.inl rfl, Or.inr rfl⟩
      · obtain ⟨f, hf, hft⟩ := covU e.1.2 (deg_pos_of_adj (Or.inr e.2)) h2
        exact ⟨f, hf, _, Or.inr rfl, hft⟩
  · intro e hb
    simp only [FA, FB, FC, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
      at hb
    rcases hb with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨u, h⟩
    · cases h
    · cases h
    · have := (hg u.1 u.2).1
      rw [h] at this
      exact this trivial
  · have w1 := sum_union_le (FA ∪ FB) FC (fun f => f.weight M) (weight_nonneg hM)
    have w2 := sum_union_le FA FB (fun f => f.weight M) (weight_nonneg hM)
    have w3 := sum_image_le A HEdge.rgt (fun f => f.weight M) (weight_nonneg hM)
    have w4 := sum_image_le B HEdge.lft (fun f => f.weight M) (weight_nonneg hM)
    have w5 := sum_image_le (rest R I).attach (fun u => g u.1 u.2) (fun f => f.weight M)
      (weight_nonneg hM)
    have w6 : ∑ u ∈ (rest R I).attach, (g u.1 u.2).weight M = ∑ u ∈ rest R I, c0 R u := by
      rw [← Finset.sum_attach (rest R I) (c0 R)]
      exact Finset.sum_congr rfl (fun u _ => (hg u.1 u.2).2.2)
    have w3' : ∑ b ∈ FA, b.weight M ≤ ∑ e ∈ A, 1 / (deg R e.1.1 : ℚ) :=
      w3.trans (le_of_eq (Finset.sum_congr rfl (fun e _ => by simp [HEdge.weight])))
    have w4' : ∑ b ∈ FB, b.weight M ≤ ∑ e ∈ B, 1 / (deg R e.1.2 : ℚ) :=
      w4.trans (le_of_eq (Finset.sum_congr rfl (fun e _ => by simp [HEdge.weight])))
    have w5' : ∑ b ∈ FC, b.weight M ≤ ∑ u ∈ rest R I, c0 R u := w5.trans (le_of_eq w6)
    have w1' : edsWeight M (FA ∪ FB ∪ FC) ≤
        ∑ a ∈ FA ∪ FB, a.weight M + ∑ a ∈ FC, a.weight M := w1
    have w2' : ∑ a ∈ FA ∪ FB, a.weight M ≤ ∑ a ∈ FA, a.weight M + ∑ a ∈ FB, a.weight M := w2
    have hcost : cost R I = ∑ e ∈ A, 1 / (deg R e.1.1 : ℚ) + ∑ e ∈ B, 1 / (deg R e.1.2 : ℚ) +
        ∑ u ∈ rest R I, c0 R u := rfl
    rw [hcost]
    linarith

theorem border_weight {M : ℚ} (hM : 0 ≤ M) {F : Finset (HEdge R)} {e : Edge R}
    (hF : HEdge.border e ∈ F) : M ≤ edsWeight M F := by
  have := Finset.single_le_sum (f := fun f : HEdge R => f.weight M)
    (fun f _ => weight_nonneg hM f) hF
  simpa [HEdge.weight, edsWeight] using this

/-- All the edges `lft` and `rgt`. -/
noncomputable def F0 (R : V → V → Prop) : Finset (HEdge R) :=
  Finset.univ.image HEdge.lft ∪ Finset.univ.image HEdge.rgt

theorem F0_isEDS : IsEDS (F0 R) := by
  intro h
  cases h with
  | border e => exact ⟨HEdge.lft e, by simp [F0], Sum.inl e.1.1, Or.inl rfl, Or.inl rfl⟩
  | lft e => exact ⟨HEdge.lft e, by simp [F0], Sum.inl e.1.1, Or.inl rfl, Or.inl rfl⟩
  | rgt e => exact ⟨HEdge.rgt e, by simp [F0], Sum.inr e, Or.inl rfl, Or.inl rfl⟩

theorem optimum_borderless {M : ℚ} (hM : edsWeight M (F0 R) < M) {F : Finset (HEdge R)}
    (hw : edsWeight M F ≤ edsWeight M (F0 R)) (e : Edge R) : HEdge.border e ∉ F := by
  intro hF
  have h0 : 0 ≤ M := by
    by_contra hneg
    push Not at hneg
    have : 0 ≤ edsWeight M (F0 R) := by
      unfold edsWeight F0
      refine Finset.sum_nonneg (fun f hf => ?_)
      simp only [F0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp [HEdge.weight]
    linarith
  have := border_weight h0 hF
  linarith

theorem deg_split (hloop : ∀ x, ¬ R x x) (x : V) :
    (Finset.univ.filter (fun e : Edge R => e.1.1 = x)).card +
      (Finset.univ.filter (fun e : Edge R => e.1.2 = x)).card = deg R x := by
  unfold deg
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro e _ h1 h2
  have := e.2
  rw [h1, h2] at this
  exact hloop x this

theorem pay_eq (hloop : ∀ x, ¬ R x x) (I : Finset V) :
    pay R I = ((I.filter (fun x => 0 < deg R x)).card : ℚ) := by
  unfold pay
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ e : Edge R,
      ((if e.1.1 ∈ I then 1 / (deg R e.1.1 : ℚ) else 0) +
        (if e.1.2 ∈ I then 1 / (deg R e.1.2 : ℚ) else 0)) =
      ∑ x ∈ I, ((if e.1.1 = x then 1 / (deg R x : ℚ) else 0) +
        (if e.1.2 = x then 1 / (deg R x : ℚ) else 0)) := by
    intro e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_comm]
  have h2 : ∀ x ∈ I, ∑ e : Edge R, ((if e.1.1 = x then 1 / (deg R x : ℚ) else 0) +
      (if e.1.2 = x then 1 / (deg R x : ℚ) else 0)) =
      if 0 < deg R x then 1 else 0 := by
    intro x _
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← add_mul, ← Nat.cast_add, deg_split hloop x]
    by_cases hd : 0 < deg R x
    · have : (deg R x : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      simp [hd, this]
    · have h0 : deg R x = 0 := by omega
      simp [h0]
  rw [Finset.sum_congr rfl h2, Finset.sum_boole]

end Cost

end Patricia
