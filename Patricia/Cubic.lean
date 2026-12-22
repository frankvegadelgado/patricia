module

public import Patricia.Cost

@[expose] public section

/-!
# The triangle graph of a cubic graph

For a cubic graph the minimum weight of an edge dominating set of the triangle graph is
`(n - ρ) / 3`, where `ρ` is the largest size of a 2-packing (a set of vertices with pairwise disjoint
closed neighbourhoods). Every 2-packing `J` gives an edge dominating set of weight at most
`(n - |J|) / 3`.
-/

open scoped Classical

namespace Patricia

section Cubic

variable {V : Type*} {R : V → V → Prop} [Fintype V] [DecidableEq V] [DecidableRel R]

/-- A cubic graph without loops and without two edges on the same pair of vertices. -/
structure Cubic (R : V → V → Prop) [Fintype V] [DecidableEq V] [DecidableRel R] : Prop where
  loopless : ∀ x, ¬ R x x
  anti : ∀ x y, R x y → ¬ R y x
  deg3 : ∀ x, deg R x = 3

/-- The neighbours of `u`. -/
noncomputable def nb (R : V → V → Prop) (u : V) : Finset V := Finset.univ.filter (fun y => Adj R u y)

/-- `u` and its neighbours. -/
noncomputable def closed (R : V → V → Prop) (u : V) : Finset V := insert u (nb R u)

/-- No two vertices of `I` are joined by an edge. -/
def Indep (R : V → V → Prop) (I : Finset V) : Prop := ∀ x ∈ I, ∀ y ∈ I, ¬ R x y

/-- A 2-packing: the sets `closed x` of the vertices of `J` are pairwise disjoint. -/
def IsPacking (R : V → V → Prop) (J : Finset V) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (closed R x) (closed R y)

/-- A 2-packing to which no vertex can be added. -/
def IsMaximalPacking (R : V → V → Prop) (J : Finset V) : Prop :=
  IsPacking R J ∧ ∀ v, v ∉ J → ¬ IsPacking R (insert v J)

/-- The largest size of a 2-packing. -/
noncomputable def pack (R : V → V → Prop) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter (fun J => IsPacking R J)).sup Finset.card

theorem adj_symm {a b : V} (h : Adj R a b) : Adj R b a := Or.symm h

theorem mem_nb {u y : V} : y ∈ nb R u ↔ Adj R u y := by simp [nb]

theorem mem_closed {u y : V} : y ∈ closed R u ↔ y = u ∨ Adj R u y := by
  simp [closed, mem_nb]

theorem self_notMem_nb (hG : Cubic R) (u : V) : u ∉ nb R u := by
  intro h
  rcases mem_nb.1 h with h | h <;> exact hG.loopless u h

theorem card_nb (hG : Cubic R) (u : V) : (nb R u).card = 3 := by
  set A : Finset (Edge R) := Finset.univ.filter (fun e => e.1.1 = u) with hAd
  set B : Finset (Edge R) := Finset.univ.filter (fun e => e.1.2 = u) with hBd
  have hA : nb R u = A.image (fun e => e.1.2) ∪ B.image (fun e => e.1.1) := by
    ext y
    simp only [mem_nb, Adj, Finset.mem_union, Finset.mem_image, hAd, hBd, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨⟨(u, y), h⟩, rfl, rfl⟩
      · exact Or.inr ⟨⟨(y, u), h⟩, rfl, rfl⟩
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact Or.inl (by rw [← he]; exact e.2)
      · exact Or.inr (by rw [← he]; exact e.2)
  have hdis : Disjoint (A.image (fun e => e.1.2)) (B.image (fun e => e.1.1)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_image, hAd, hBd, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    obtain ⟨e, he, rfl⟩ := hy
    obtain ⟨e', he', he''⟩ := hy'
    have h1 : R u e.1.2 := by rw [← he]; exact e.2
    have h2 : R e.1.2 u := by rw [← he'', ← he']; exact e'.2
    exact hG.anti _ _ h1 h2
  have hinj1 : Set.InjOn (fun e : Edge R => e.1.2) A := by
    intro e he e' he' h
    simp only [Finset.mem_coe, hAd, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact Subtype.ext (Prod.ext (he.trans he'.symm) h)
  have hinj2 : Set.InjOn (fun e : Edge R => e.1.1) B := by
    intro e he e' he' h
    simp only [Finset.mem_coe, hBd, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact Subtype.ext (Prod.ext h (he.trans he'.symm))
  rw [hA, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2, hAd, hBd, deg_split hG.loopless u, hG.deg3 u]

theorem card_closed (hG : Cubic R) (u : V) : (closed R u).card = 4 := by
  rw [closed, Finset.card_insert_of_notMem (self_notMem_nb hG u), card_nb hG u]

theorem nbrMax_eq (hG : Cubic R) (u : V) : nbrMax R u = 3 := by
  obtain ⟨y, hy⟩ : (nb R u).Nonempty :=
    Finset.card_pos.1 (by rw [card_nb hG u]; norm_num)
  apply le_antisymm
  · exact Finset.sup_le (fun z _ => (hG.deg3 z).le)
  · have := Finset.le_sup (f := deg R)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_nb.1 hy⟩ :
        y ∈ Finset.univ.filter (fun y => Adj R u y))
    rwa [hG.deg3 y] at this

theorem c0_eq (hG : Cubic R) (u : V) : c0 R u = 1 / 3 := by
  simp [c0, nbrMax_eq hG u]

theorem disjoint_biUnion {I : Finset V} (hI : Indep R I) : Disjoint I (I.biUnion (nb R)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 hx'
  rcases mem_nb.1 hxy with h | h
  · exact hI y hy x hx h
  · exact hI x hx y hy h

/-- The cost of an independent set `I` in a cubic graph. -/
theorem cost_eq (hG : Cubic R) {I : Finset V} (hI : Indep R I) :
    3 * cost R I = (Fintype.card V : ℚ) + 2 * I.card - (I.biUnion (nb R)).card := by
  have hdis := disjoint_biUnion hI
  have hrest : rest R I = (I ∪ I.biUnion (nb R))ᶜ := by
    ext u
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_union, Finset.mem_biUnion, mem_nb, not_or, not_exists, not_and]
    constructor
    · rintro ⟨_, huI, hnb⟩
      exact ⟨huI, fun y hy hadj => hnb y hy (adj_symm hadj)⟩
    · rintro ⟨huI, hnb⟩
      exact ⟨by rw [hG.deg3]; norm_num, huI, fun y hy hadj => hnb y hy (adj_symm hadj)⟩
  have h1 : (I ∪ I.biUnion (nb R)).card + (rest R I).card = Fintype.card V := by
    rw [hrest]; exact Finset.card_add_card_compl _
  have h2 := Finset.card_union_of_disjoint hdis
  have h3 : I.card + (I.biUnion (nb R)).card + (rest R I).card = Fintype.card V := by omega
  have h4 : (I.card : ℚ) + (I.biUnion (nb R)).card + (rest R I).card = Fintype.card V := by
    exact_mod_cast h3
  have hpay : pay R I = I.card := by
    rw [pay_eq hG.loopless, Finset.filter_true_of_mem (fun x _ => by rw [hG.deg3]; norm_num)]
  have hsum : ∑ u ∈ rest R I, c0 R u = (rest R I).card / 3 := by
    rw [Finset.sum_congr rfl (fun u _ => c0_eq hG u), Finset.sum_const, nsmul_eq_mul]; ring
  unfold cost
  rw [hpay, hsum]
  linarith

theorem packing_indep (hG : Cubic R) {J : Finset V} (hJ : IsPacking R J) : Indep R J := by
  intro x hx y hy hxy
  by_cases h : x = y
  · subst h; exact hG.loopless x hxy
  · have hd := hJ x hx y hy h
    have hy1 : y ∈ closed R y := Finset.mem_insert_self _ _
    have hy2 : y ∈ closed R x := Finset.mem_insert_of_mem (mem_nb.2 (Or.inl hxy))
    exact Finset.disjoint_left.1 hd hy2 hy1

theorem card_nb_union (hG : Cubic R) {J : Finset V} (hJ : IsPacking R J) :
    (J.biUnion (nb R)).card = 3 * J.card := by
  rw [Finset.card_biUnion (fun x hx y hy hxy =>
    Finset.disjoint_of_subset_left (Finset.subset_insert _ _)
      (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) (hJ x hx y hy hxy)))]
  rw [Finset.sum_congr rfl (fun x _ => card_nb hG x), Finset.sum_const, smul_eq_mul, mul_comm]

/-- The cost of a 2-packing. -/
theorem cost_packing (hG : Cubic R) {J : Finset V} (hJ : IsPacking R J) :
    3 * cost R J = (Fintype.card V : ℚ) - J.card := by
  rw [cost_eq hG (packing_indep hG hJ), card_nb_union hG hJ]
  push_cast
  ring

theorem four_le (hG : Cubic R) {J : Finset V} (hJ : IsPacking R J) :
    4 * J.card ≤ Fintype.card V := by
  have hdis := disjoint_biUnion (packing_indep hG hJ)
  have := Finset.card_le_univ (J ∪ J.biUnion (nb R))
  rw [Finset.card_union_of_disjoint hdis, card_nb_union hG hJ] at this
  omega

theorem exists_packing_le (hG : Cubic R) :
    ∀ (k : ℕ) (I : Finset V), I.card = k → Indep R I →
      ∃ J, IsPacking R J ∧ cost R J ≤ cost R I := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro I hk hI
    by_cases hP : IsPacking R I
    · exact ⟨I, hP, le_rfl⟩
    · unfold IsPacking at hP
      push Not at hP
      obtain ⟨x, hx, y, hy, hxy, hnd⟩ := hP
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hzx, hzy⟩ := hnd
      have hnadj : ¬ Adj R x y := fun h => h.elim (hI x hx y hy) (hI y hy x hx)
      have hzx' : Adj R x z := by
        rcases mem_closed.1 hzx with h | h
        · subst h
          rcases mem_closed.1 hzy with h' | h'
          · exact absurd h' hxy
          · exact absurd (adj_symm h') hnadj
        · exact h
      have hzy' : Adj R y z := by
        rcases mem_closed.1 hzy with h | h
        · subst h
          rcases mem_closed.1 hzx with h' | h'
          · exact absurd h'.symm hxy
          · exact absurd h' hnadj
        · exact h
      have hI' : Indep R (I.erase x) :=
        fun a ha b hb => hI a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have hcard : (I.erase x).card + 1 = I.card := Finset.card_erase_add_one hx
      have hy' : y ∈ I.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
      have hsub : I.biUnion (nb R) ⊆ (I.erase x).biUnion (nb R) ∪ (nb R x).erase z := by
        intro w hw
        obtain ⟨a, ha, hwa⟩ := Finset.mem_biUnion.1 hw
        by_cases hax : a = x
        · subst hax
          by_cases hwz : w = z
          · subst hwz
            exact Finset.mem_union_left _
              (Finset.mem_biUnion.2 ⟨y, hy', mem_nb.2 hzy'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hwz, hwa⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_biUnion.2 ⟨a, Finset.mem_erase.2 ⟨hax, ha⟩, hwa⟩)
      have hg : (I.biUnion (nb R)).card ≤ ((I.erase x).biUnion (nb R)).card + 2 := by
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        have : ((nb R x).erase z).card = 2 := by
          rw [Finset.card_erase_of_mem (mem_nb.2 hzx'), card_nb hG x]
        omega
      have hlt : (I.erase x).card < k := by omega
      obtain ⟨J, hJ, hc⟩ := ih _ hlt (I.erase x) rfl hI'
      refine ⟨J, hJ, hc.trans ?_⟩
      have e1 := cost_eq hG hI
      have e2 := cost_eq hG hI'
      have c1 : ((I.erase x).card : ℚ) + 1 = I.card := by exact_mod_cast hcard
      have c2 : ((I.biUnion (nb R)).card : ℚ) ≤ ((I.erase x).biUnion (nb R)).card + 2 := by
        exact_mod_cast hg
      linarith

theorem le_pack {J : Finset V} (hJ : IsPacking R J) : J.card ≤ pack R :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩)

theorem exists_pack : ∃ J : Finset V, IsPacking R J ∧ J.card = pack R := by
  have hne : ((Finset.univ : Finset (Finset V)).filter (fun J => IsPacking R J)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => by simp at hx⟩⟩
  obtain ⟨J, hJ, hs⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨J, (Finset.mem_filter.1 hJ).2, hs.symm⟩

/-- The value of an optimal edge dominating set without edges `border` of the triangle graph of a
cubic graph is `(n - ρ) / 3`, where `ρ` is the largest size of a 2-packing. -/
theorem cubic_optimum (hG : Cubic R) {M : ℚ} (hM : 0 ≤ M) :
    (∀ F : Finset (HEdge R), IsEDS F → (∀ e, HEdge.border e ∉ F) →
      ((Fintype.card V : ℚ) - pack R) / 3 ≤ edsWeight M F) ∧
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      edsWeight M F ≤ ((Fintype.card V : ℚ) - pack R) / 3 := by
  constructor
  · intro F hF hb
    obtain ⟨I, hI, hc⟩ := lower_spec hM hF hb
    obtain ⟨J, hJ, hcJ⟩ := exists_packing_le hG _ I rfl hI
    have h1 := cost_packing hG hJ
    have h2 : (J.card : ℚ) ≤ pack R := by exact_mod_cast le_pack hJ
    linarith
  · obtain ⟨J, hJ, hcard⟩ := exists_pack (R := R)
    obtain ⟨F, hF, hb, hw⟩ := upper_spec hM J (packing_indep hG hJ)
    refine ⟨F, hF, hb, ?_⟩
    have h1 := cost_packing hG hJ
    rw [hcard] at h1
    linarith

theorem pack_le (hG : Cubic R) : 4 * pack R ≤ Fintype.card V := by
  obtain ⟨J, hJ, hc⟩ := exists_pack (R := R)
  have := four_le hG hJ
  omega

/-- The optimum is at least `n / 4`. -/
theorem optimum_ge (hG : Cubic R) :
    (Fintype.card V : ℚ) / 4 ≤ ((Fintype.card V : ℚ) - pack R) / 3 := by
  have : (4 : ℚ) * pack R ≤ Fintype.card V := by exact_mod_cast pack_le hG
  linarith

/-- If `J` is a 2-packing with `a * ρ ≤ |J|`, then the edge dominating set built from `J` is
within `(4 - a) / 3` of the optimum. -/
theorem ratio_of_approx (hG : Cubic R) {J : Finset V} (hJ : IsPacking R J) {a : ℚ}
    (ha : a ≤ 1) (hJa : a * pack R ≤ J.card) :
    cost R J ≤ (4 - a) / 3 * (((Fintype.card V : ℚ) - pack R) / 3) := by
  have h1 := cost_packing hG hJ
  have h4 : (4 : ℚ) * pack R ≤ Fintype.card V := by exact_mod_cast pack_le hG
  have h5 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h4)
  nlinarith

theorem ratio_seven_sixths (hG : Cubic R) {J : Finset V} (hJ : IsPacking R J)
    (hJa : (1 / 2 : ℚ) * pack R ≤ J.card) :
    cost R J ≤ 7 / 6 * (((Fintype.card V : ℚ) - pack R) / 3) := by
  have := ratio_of_approx hG hJ (a := 1 / 2) (by norm_num) hJa
  linarith

theorem ratio_eight_fifteenths (hG : Cubic R) {J : Finset V} (hJ : IsPacking R J)
    (hJa : (8 / 15 : ℚ) * pack R ≤ J.card) :
    cost R J ≤ 52 / 45 * (((Fintype.card V : ℚ) - pack R) / 3) := by
  have := ratio_of_approx hG hJ (a := 8 / 15) (by norm_num) hJa
  linarith

/-- Exactly when a 2-packing gives `7/6`. -/
theorem seven_sixths_iff (hG : Cubic R) {J : Finset V} (hJ : IsPacking R J) :
    cost R J ≤ 7 / 6 * (((Fintype.card V : ℚ) - pack R) / 3) ↔
      7 * (pack R : ℚ) - Fintype.card V ≤ 6 * J.card := by
  have h1 := cost_packing hG hJ
  constructor <;> intro h <;> linarith

theorem exists_close {J : Finset V} (hJ : IsMaximalPacking R J) {v : V} (hv : v ∉ J) :
    ∃ y ∈ J, ¬ Disjoint (closed R v) (closed R y) := by
  have h := hJ.2 v hv
  unfold IsPacking at h
  push Not at h
  obtain ⟨a, ha, b, hb, hab, hnd⟩ := h
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact ⟨b, hb, hnd⟩
  · exact ⟨a, ha, fun h => hnd h.symm⟩
  · exact absurd (hJ.1 a ha b hb hab) hnd

/-- The vertices at distance at most two from `y`. -/
noncomputable def ball (R : V → V → Prop) (y : V) : Finset V :=
  insert y (nb R y ∪ (nb R y).biUnion (fun a => (nb R a).erase y))

theorem card_ball (hG : Cubic R) (y : V) : (ball R y).card ≤ 10 := by
  have hi := Finset.card_insert_le y
    (nb R y ∪ (nb R y).biUnion (fun a => (nb R a).erase y))
  have hu := Finset.card_union_le (nb R y) ((nb R y).biUnion (fun a => (nb R a).erase y))
  have h1 : ((nb R y).biUnion (fun a => (nb R a).erase y)).card ≤ (nb R y).card * 2 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun a ha => ?_)
    rw [Finset.card_erase_of_mem (mem_nb.2 (adj_symm (mem_nb.1 ha))), card_nb hG a]
  have h2 := card_nb hG y
  unfold ball
  omega

theorem mem_ball {v y : V} (h : ¬ Disjoint (closed R v) (closed R y)) : v ∈ ball R y := by
  obtain ⟨z, hzv, hzy⟩ := Finset.not_disjoint_iff.1 h
  unfold ball
  rcases mem_closed.1 hzv with hv | hv <;> rcases mem_closed.1 hzy with hy | hy
  · subst hv; subst hy; exact Finset.mem_insert_self _ _
  · subst hv
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_nb.2 hy))
  · subst hy
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_nb.2 (adj_symm hv)))
  · by_cases hvy : v = y
    · subst hvy; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨z, mem_nb.2 hy, Finset.mem_erase.2 ⟨hvy, mem_nb.2 (adj_symm hv)⟩⟩))

/-- A maximal 2-packing has at least `n / 10` vertices. -/
theorem maximal_card (hG : Cubic R) {J : Finset V} (hJ : IsMaximalPacking R J) :
    Fintype.card V ≤ 10 * J.card := by
  have hcov : (Finset.univ : Finset V) ⊆ J.biUnion (ball R) := by
    intro v _
    by_cases hv : v ∈ J
    · exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_insert_self _ _⟩
    · obtain ⟨y, hy, hnd⟩ := exists_close hJ hv
      exact Finset.mem_biUnion.2 ⟨y, hy, mem_ball hnd⟩
  have h1 := Finset.card_le_card hcov
  have h2 : (J.biUnion (ball R)).card ≤ J.card * 10 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => card_ball hG y)
  rw [Finset.card_univ] at h1
  omega

theorem exists_maximal : ∃ J : Finset V, IsMaximalPacking R J := by
  obtain ⟨J, hJ, hc⟩ := exists_pack (R := R)
  refine ⟨J, hJ, fun v hv hp => ?_⟩
  have h1 := le_pack hp
  rw [Finset.card_insert_of_notMem hv] at h1
  omega

/-- A maximal 2-packing gives `6/5`. -/
theorem maximal_ratio (hG : Cubic R) {J : Finset V} (hJ : IsMaximalPacking R J) :
    cost R J ≤ 6 / 5 * (((Fintype.card V : ℚ) - pack R) / 3) := by
  have h1 := cost_packing hG hJ.1
  have h2 : (Fintype.card V : ℚ) ≤ 10 * J.card := by exact_mod_cast maximal_card hG hJ
  have h3 := optimum_ge hG
  linarith

/-- A maximal 2-packing gives `7/6` when `35 ρ ≤ 8 n`. -/
theorem maximal_seven_sixths (hG : Cubic R) {J : Finset V} (hJ : IsMaximalPacking R J)
    (hρ : 35 * (pack R : ℚ) ≤ 8 * Fintype.card V) :
    cost R J ≤ 7 / 6 * (((Fintype.card V : ℚ) - pack R) / 3) := by
  have h2 : (Fintype.card V : ℚ) ≤ 10 * J.card := by exact_mod_cast maximal_card hG hJ
  exact (seven_sixths_iff hG hJ.1).2 (by linarith)

theorem border_free_F0 : ∀ e : Edge R, HEdge.border e ∉ F0 R := by
  intro e h
  simp [F0] at h

/-- The minimum weight of an edge dominating set of the triangle graph of a cubic graph. -/
theorem cubic_optimum_global (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M) :
    (∀ F : Finset (HEdge R), IsEDS F →
      ((Fintype.card V : ℚ) - pack R) / 3 ≤ edsWeight M F) ∧
    ∃ F : Finset (HEdge R), IsEDS F ∧ edsWeight M F ≤ ((Fintype.card V : ℚ) - pack R) / 3 := by
  obtain ⟨h1, F, hF, _, hw⟩ := cubic_optimum hG hM0
  refine ⟨fun F' hF' => ?_, F, hF, hw⟩
  by_cases hb : ∀ e, HEdge.border e ∉ F'
  · exact h1 F' hF' hb
  · push Not at hb
    obtain ⟨e, he⟩ := hb
    have h2 := border_weight hM0 he
    have h3 := h1 (F0 R) F0_isEDS border_free_F0
    linarith

/-- The optimum is at least `n / 4`. -/
theorem optimum_global_ge (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M)
    {F : Finset (HEdge R)} (hF : IsEDS F) : (Fintype.card V : ℚ) / 4 ≤ edsWeight M F :=
  (optimum_ge hG).trans ((cubic_optimum_global hG hM0 hM).1 F hF)

/-- Maximum 2-packing reduces to the minimum weight edge dominating set of the triangle graph. -/
theorem pack_ge_iff (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M) (k : ℚ) :
    k ≤ pack R ↔ ∃ F : Finset (HEdge R), IsEDS F ∧
      edsWeight M F ≤ ((Fintype.card V : ℚ) - k) / 3 := by
  obtain ⟨h1, F, hF, hw⟩ := cubic_optimum_global hG hM0 hM
  constructor
  · intro hk
    exact ⟨F, hF, by linarith⟩
  · rintro ⟨F', hF', hw'⟩
    have := h1 F' hF'
    linarith

/-- A 2-packing `J` with `a * ρ ≤ |J|` gives an edge dominating set within `(4 - a) / 3` of the
optimum. -/
theorem approx_of_packing (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M)
    {J : Finset V} (hJ : IsPacking R J) {a : ℚ} (ha : a ≤ 1) (hJa : a * pack R ≤ J.card) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ (4 - a) / 3 * edsWeight M F' := by
  obtain ⟨F, hF, hb, hw⟩ := upper_spec hM0 J (packing_indep hG hJ)
  refine ⟨F, hF, hb, fun F' hF' => ?_⟩
  have h1 := ratio_of_approx hG hJ ha hJa
  have h2 := (cubic_optimum_global hG hM0 hM).1 F' hF'
  have h3 : 0 ≤ (4 - a) / 3 := by linarith
  have := mul_le_mul_of_nonneg_left h2 h3
  linarith

/-- A maximal 2-packing gives the ratio `6/5`. -/
theorem approx_maximal (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M)
    {J : Finset V} (hJ : IsMaximalPacking R J) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ 6 / 5 * edsWeight M F' := by
  obtain ⟨F, hF, hb, hw⟩ := upper_spec hM0 J (packing_indep hG hJ.1)
  refine ⟨F, hF, hb, fun F' hF' => ?_⟩
  have h1 := maximal_ratio hG hJ
  have h2 := (cubic_optimum_global hG hM0 hM).1 F' hF'
  linarith

/-- A maximal 2-packing gives the ratio `7/6` when `35 ρ ≤ 8 n`. -/
theorem approx_maximal_seven_sixths (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M)
    (hM : edsWeight M (F0 R) < M) {J : Finset V} (hJ : IsMaximalPacking R J)
    (hρ : 35 * (pack R : ℚ) ≤ 8 * Fintype.card V) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ 7 / 6 * edsWeight M F' := by
  obtain ⟨F, hF, hb, hw⟩ := upper_spec hM0 J (packing_indep hG hJ.1)
  refine ⟨F, hF, hb, fun F' hF' => ?_⟩
  have h1 := maximal_seven_sixths hG hJ hρ
  have h2 := (cubic_optimum_global hG hM0 hM).1 F' hF'
  linarith

/-- A 2-packing `J` with `ρ ≤ c |J|` gives an edge dominating set within `(4 - 1/c) / 3` of the
optimum. -/
theorem approx_of_ratio (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M)
    {J : Finset V} (hJ : IsPacking R J) {c : ℚ} (hc : 1 ≤ c) (hJc : (pack R : ℚ) ≤ c * J.card) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ (4 - 1 / c) / 3 * edsWeight M F' := by
  have hc0 : 0 < c := by linarith
  refine approx_of_packing hG hM0 hM hJ (a := 1 / c) ?_ ?_
  · rw [div_le_one hc0]; exact hc
  · rw [div_mul_eq_mul_div, div_le_iff₀ hc0]; linarith

/-- A 2-packing `J` with `ρ ≤ 2 |J|` gives the ratio `7/6`. -/
theorem approx_seven_sixths (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M)
    {J : Finset V} (hJ : IsPacking R J) (hJc : (pack R : ℚ) ≤ 2 * J.card) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ 7 / 6 * edsWeight M F' := by
  obtain ⟨F, hF, hb, h⟩ := approx_of_ratio hG hM0 hM hJ (c := 2) (by norm_num) hJc
  exact ⟨F, hF, hb, fun F' hF' => by
    have := h F' hF'
    norm_num at this
    exact this⟩

/-- Every 2-packing `J` gives an edge dominating set without borders of weight at most
`(n - |J|) / 3`. -/
theorem eds_of_packing (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) {J : Finset V}
    (hJ : IsPacking R J) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      edsWeight M F ≤ ((Fintype.card V : ℚ) - J.card) / 3 := by
  obtain ⟨F, hF, hb, hw⟩ := upper_spec hM0 J (packing_indep hG hJ)
  have := cost_packing hG hJ
  exact ⟨F, hF, hb, by linarith⟩

/-- A 2-packing `J` with `ρ ≤ (15/8) |J|` gives the ratio `52/45`. -/
theorem approx_fifty_two_forty_fifths (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M)
    (hM : edsWeight M (F0 R) < M) {J : Finset V} (hJ : IsPacking R J)
    (hJc : (pack R : ℚ) ≤ 15 / 8 * J.card) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ 52 / 45 * edsWeight M F' := by
  obtain ⟨F, hF, hb, h⟩ := approx_of_ratio hG hM0 hM hJ (c := 15 / 8) (by norm_num) hJc
  exact ⟨F, hF, hb, fun F' hF' => by
    have := h F' hF'
    norm_num at this
    exact this⟩

end Cubic

end Patricia
