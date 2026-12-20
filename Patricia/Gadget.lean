module

public import Patricia.Semantics

@[expose] public section

/-!
# The reduction from cubic 1-in-3 SAT to cubic 1-in-4 SAT

Take three disjoint copies of the formula. For the `j`-th clause `(a, b, c)` introduce five fresh
variables `p, q, f₀, f₁, f₂` and the three clauses `(p, q, f₀, f₁)`, `(p, q, f₀, f₂)`,
`(p, q, f₁, f₂)`. Exactly one of the two variables `p, q` is true and `f₀ = f₁ = f₂ = false`.
The `k`-th copy of the clause becomes `(aₖ, bₖ, cₖ, fₖ)`. Every variable then occurs exactly
three times.
-/

namespace Patricia

/-- The variable `v` of the `k`-th copy of the source formula. -/
def srcVar (k : ℕ) (v : Variable) : Variable := true :: (List.replicate k true ++ false :: v)

/-- The fresh variable number `t` of the gadget of the `j`-th clause. -/
def gadVar (j t : ℕ) : Variable :=
  false :: (List.replicate j true ++ false :: List.replicate t true)

theorem replicate_false_inj : ∀ {k k' : ℕ} {v v' : Variable},
    List.replicate k true ++ false :: v = List.replicate k' true ++ false :: v' → k = k' ∧ v = v'
  | 0, 0, v, v', h => by simpa using h
  | 0, k' + 1, v, v', h => by simp [List.replicate_succ] at h
  | k + 1, 0, v, v', h => by simp [List.replicate_succ] at h
  | k + 1, k' + 1, v, v', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := replicate_false_inj h
    exact ⟨by omega, h2⟩

@[simp] theorem srcVar_eq {k k' : ℕ} {v v' : Variable} :
    srcVar k v = srcVar k' v' ↔ k = k' ∧ v = v' := by
  constructor
  · intro h
    simp only [srcVar, List.cons.injEq, true_and] at h
    exact replicate_false_inj h
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem gadVar_eq {j j' t t' : ℕ} : gadVar j t = gadVar j' t' ↔ j = j' ∧ t = t' := by
  constructor
  · intro h
    simp only [gadVar, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := replicate_false_inj h
    have := congrArg List.length h2
    simp at this
    exact ⟨h1, this⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem srcVar_ne_gadVar (k : ℕ) (v : Variable) (j t : ℕ) : srcVar k v ≠ gadVar j t := by
  simp [srcVar, gadVar]

@[simp] theorem gadVar_ne_srcVar (k : ℕ) (v : Variable) (j t : ℕ) : gadVar j t ≠ srcVar k v := by
  simp [srcVar, gadVar]

/-- The three clauses of the gadget of the `j`-th clause. -/
def gad (j : ℕ) : Formula :=
  [[gadVar j 0, gadVar j 1, gadVar j 2, gadVar j 3],
   [gadVar j 0, gadVar j 1, gadVar j 2, gadVar j 4],
   [gadVar j 0, gadVar j 1, gadVar j 3, gadVar j 4]]

/-- The `k`-th copy of the clause `c`, padded with the `k`-th output of the gadget `j`. -/
def cp (j k : ℕ) (c : Clause) : Clause := c.map (srcVar k) ++ [gadVar j (2 + k)]

/-- Everything produced from the `j`-th clause `c`. -/
def head (j : ℕ) (c : Clause) : Formula := gad j ++ [cp j 0 c, cp j 1 c, cp j 2 c]

/-- The image of a formula whose first clause has number `j`. -/
def reduceAux : ℕ → Formula → Formula
  | _, [] => []
  | j, c :: cs => head j c ++ reduceAux (j + 1) cs

/-- The cubic monotone 1-in-4 formula of a cubic monotone 1-in-3 formula. -/
def reduce (φ : Formula) : Formula := reduceAux 0 φ

/-- Variable number `t` of the fixed unsatisfiable formula. -/
def uv (t : ℕ) : Variable := gadVar 0 t

/-- Six clauses on eight variables, every variable occurring three times, without a solution. -/
def unsatFormula : Formula :=
  [[uv 0, uv 1, uv 2, uv 3], [uv 0, uv 1, uv 4, uv 5], [uv 0, uv 1, uv 6, uv 7],
   [uv 2, uv 3, uv 4, uv 5], [uv 2, uv 3, uv 6, uv 7], [uv 4, uv 5, uv 6, uv 7]]

/-! ### Well-formedness -/

theorem gad_wellFormed (j : ℕ) : ∀ c ∈ gad j, c.WellFormed 4 := by
  intro c hc
  simp only [gad, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp [Clause.WellFormed]

theorem cp_wellFormed (j k : ℕ) {c : Clause} (hc : c.WellFormed 3) : (cp j k c).WellFormed 4 := by
  obtain ⟨hlen, hnd⟩ := hc
  refine ⟨by simp [cp, hlen], ?_⟩
  rw [cp, List.nodup_append]
  refine ⟨hnd.map (fun a b hab => (srcVar_eq.1 hab).2), by simp, ?_⟩
  intro a ha b hb
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  simp only [List.mem_singleton] at hb
  subst hb
  exact srcVar_ne_gadVar _ _ _ _

theorem reduceAux_wellFormed {φ : Formula} (h : ∀ c ∈ φ, c.WellFormed 3) :
    ∀ (i : ℕ), ∀ c ∈ reduceAux i φ, c.WellFormed 4 := by
  induction φ with
  | nil => intro i c hc; simp [reduceAux] at hc
  | cons d ds ih =>
    intro i c hc
    simp only [reduceAux, head, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (hc | rfl | rfl | rfl) | hc
    · exact gad_wellFormed _ c hc
    all_goals first
      | exact cp_wellFormed _ _ (h d (by simp))
      | exact ih (fun e he => h e (by simp [he])) _ c hc

/-- Every clause of the image has four distinct variables. -/
theorem reduce_wellFormed {φ : Formula} (h : ∀ c ∈ φ, c.WellFormed 3) :
    ∀ c ∈ reduce φ, c.WellFormed 4 := reduceAux_wellFormed h 0

theorem unsatFormula_wellFormed : ∀ c ∈ unsatFormula, c.WellFormed 4 := by
  intro c hc
  simp only [unsatFormula, uv, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Clause.WellFormed]

theorem unsatFormula_cubic : unsatFormula.Cubic := by
  unfold Formula.Cubic unsatFormula uv
  decide +kernel

/-! ### The gadget forces its outputs to be false -/

theorem gad_forces_false (τ : Variable → Bool) (j : ℕ)
    (h : ∀ c ∈ gad j, c.trueCount τ = 1) :
    τ (gadVar j 2) = false ∧ τ (gadVar j 3) = false ∧ τ (gadVar j 4) = false := by
  have h1 := h [gadVar j 0, gadVar j 1, gadVar j 2, gadVar j 3] (by simp [gad])
  have h2 := h [gadVar j 0, gadVar j 1, gadVar j 2, gadVar j 4] (by simp [gad])
  have h3 := h [gadVar j 0, gadVar j 1, gadVar j 3, gadVar j 4] (by simp [gad])
  simp only [Clause.trueCount, List.countP_cons, List.countP_nil] at h1 h2 h3
  generalize τ (gadVar j 0) = b0 at *
  generalize τ (gadVar j 1) = b1 at *
  generalize τ (gadVar j 2) = b2 at *
  generalize τ (gadVar j 3) = b3 at *
  generalize τ (gadVar j 4) = b4 at *
  revert b0 b1 b2 b3 b4
  decide

theorem unsatFormula_unsat : ¬ unsatFormula.Satisfiable 1 := by
  rintro ⟨τ, hτ⟩
  have h1 := hτ [uv 0, uv 1, uv 2, uv 3] (by simp [unsatFormula])
  have h2 := hτ [uv 0, uv 1, uv 4, uv 5] (by simp [unsatFormula])
  have h3 := hτ [uv 0, uv 1, uv 6, uv 7] (by simp [unsatFormula])
  have h4 := hτ [uv 2, uv 3, uv 4, uv 5] (by simp [unsatFormula])
  have h5 := hτ [uv 2, uv 3, uv 6, uv 7] (by simp [unsatFormula])
  have h6 := hτ [uv 4, uv 5, uv 6, uv 7] (by simp [unsatFormula])
  simp only [Clause.trueCount, List.countP_cons, List.countP_nil] at h1 h2 h3 h4 h5 h6
  generalize τ (uv 0) = b0 at *
  generalize τ (uv 1) = b1 at *
  generalize τ (uv 2) = b2 at *
  generalize τ (uv 3) = b3 at *
  generalize τ (uv 4) = b4 at *
  generalize τ (uv 5) = b5 at *
  generalize τ (uv 6) = b6 at *
  generalize τ (uv 7) = b7 at *
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide

/-! ### Every variable of the image occurs three times -/

theorem count_map_src_gad (k j t : ℕ) (c : Clause) :
    (c.map (srcVar k)).count (gadVar j t) = 0 := by
  rw [List.count_eq_zero]
  simp

theorem count_map_src (k k' : ℕ) (v : Variable) (c : Clause) :
    (c.map (srcVar k')).count (srcVar k v) = if k' = k then c.count v else 0 := by
  induction c with
  | nil => simp
  | cons a c ih =>
    by_cases h : k' = k
    · subst h
      by_cases hv : a = v
      · subst hv; simp [ih]
      · simp [ih, hv]
    · simp [ih, h]

theorem head_count_src (i : ℕ) (c : Clause) (k : ℕ) (v : Variable) :
    (head i c).flatten.count (srcVar k v) = if k < 3 then c.count v else 0 := by
  have hg : (gad i).flatten.count (srcVar k v) = 0 := by
    rw [List.count_eq_zero]
    simp [gad]
  simp only [head, List.flatten_append, List.count_append, hg]
  match k with
  | 0 => simp [cp, count_map_src]
  | 1 => simp [cp, count_map_src]
  | 2 => simp [cp, count_map_src]
  | k + 3 => simp [cp, count_map_src]

theorem head_count_gad (i : ℕ) (c : Clause) (j t : ℕ) :
    (head i c).flatten.count (gadVar j t) = if j = i ∧ t ≤ 4 then 3 else 0 := by
  by_cases hj : j = i
  · subst hj
    match t with
    | 0 => simp [head, gad, cp, count_map_src_gad]
    | 1 => simp [head, gad, cp, count_map_src_gad]
    | 2 => simp [head, gad, cp, count_map_src_gad]
    | 3 => simp [head, gad, cp, count_map_src_gad]
    | 4 => simp [head, gad, cp, count_map_src_gad]
    | t + 5 => simp [head, gad, cp, count_map_src_gad]
  · simp [head, gad, cp, count_map_src_gad, hj, Ne.symm hj]

theorem reduceAux_count_src (k : ℕ) (v : Variable) :
    ∀ (φ : Formula) (i : ℕ),
      (reduceAux i φ).flatten.count (srcVar k v) = if k < 3 then φ.flatten.count v else 0
  | [], i => by simp [reduceAux]
  | c :: cs, i => by
    simp only [reduceAux, List.flatten_append, List.flatten_cons, List.count_append,
      head_count_src, reduceAux_count_src k v cs (i + 1)]
    split_ifs <;> simp

theorem reduceAux_count_gad (j t : ℕ) :
    ∀ (φ : Formula) (i : ℕ),
      (reduceAux i φ).flatten.count (gadVar j t) =
        if i ≤ j ∧ j < i + φ.length ∧ t ≤ 4 then 3 else 0
  | [], i => by simp [reduceAux]; omega
  | c :: cs, i => by
    simp only [reduceAux, List.flatten_append, List.count_append, head_count_gad,
      reduceAux_count_gad j t cs (i + 1), List.length_cons]
    split_ifs <;> omega

theorem reduceAux_mem {φ : Formula} :
    ∀ (i : ℕ) {x : Variable}, x ∈ (reduceAux i φ).flatten →
      (∃ k, k < 3 ∧ ∃ v ∈ φ.flatten, x = srcVar k v) ∨
      ∃ j t, i ≤ j ∧ j < i + φ.length ∧ t ≤ 4 ∧ x = gadVar j t := by
  induction φ with
  | nil => intro i x hx; simp [reduceAux] at hx
  | cons d ds ih =>
    intro i x hx
    simp only [reduceAux, List.flatten_append, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [head, gad, cp, List.flatten_append, List.mem_append, List.flatten_cons,
        List.flatten_nil, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
      rcases hx with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
          ((⟨v, hv, rfl⟩ | rfl) | (⟨v, hv, rfl⟩ | rfl) | (⟨v, hv, rfl⟩ | rfl))
      all_goals first
        | (right; exact ⟨i, _, by omega, by simp, by omega, rfl⟩)
        | (left; exact ⟨_, by omega, _, List.mem_flatten.2 ⟨d, List.mem_cons_self, hv⟩, rfl⟩)
    · rcases ih (i + 1) hx with ⟨k, hk, v, hv, rfl⟩ | ⟨j, t, h1, h2, h3, rfl⟩
      · refine Or.inl ⟨k, hk, v, ?_, rfl⟩
        obtain ⟨c, hc, hv'⟩ := List.mem_flatten.1 hv
        exact List.mem_flatten.2 ⟨c, List.mem_cons_of_mem _ hc, hv'⟩
      · right; exact ⟨j, t, by omega, by simp; omega, h3, rfl⟩

/-- The image of a cubic formula is cubic. -/
theorem reduce_cubic {φ : Formula} (h : φ.Cubic) : (reduce φ).Cubic := by
  intro x hx
  rcases reduceAux_mem 0 hx with ⟨k, hk, v, hv, rfl⟩ | ⟨j, t, h1, h2, h3, rfl⟩
  · rw [reduce, reduceAux_count_src, if_pos hk]
    exact h v hv
  · rw [reduce, reduceAux_count_gad, if_pos ⟨h1, by simpa using h2, h3⟩]

/-! ### Completeness and soundness -/

/-- The assignment of the image built from an assignment `σ` of the source. -/
def extend (σ : Variable → Bool) : Variable → Bool
  | true :: r => σ ((r.dropWhile id).tail)
  | false :: r => decide (r.dropWhile id = [false])
  | [] => false

theorem dropWhile_replicate : ∀ (k : ℕ) (w : Variable),
    (List.replicate k true ++ false :: w).dropWhile id = false :: w
  | 0, w => by simp
  | k + 1, w => by simp [List.replicate_succ, List.dropWhile, dropWhile_replicate k w]

theorem extend_srcVar (σ : Variable → Bool) (k : ℕ) (v : Variable) :
    extend σ (srcVar k v) = σ v := by
  simp [srcVar, extend, dropWhile_replicate]

theorem extend_gadVar (σ : Variable → Bool) (j t : ℕ) :
    extend σ (gadVar j t) = decide (t = 0) := by
  cases t <;> simp [gadVar, extend, dropWhile_replicate]

theorem mem_reduceAux_of_mem {φ : Formula} :
    ∀ (i : ℕ) {c : Clause}, c ∈ φ → ∃ j, ∀ d ∈ head j c, d ∈ reduceAux i φ := by
  induction φ with
  | nil => intro i c hc; simp at hc
  | cons e es ih =>
    intro i c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨i, fun d hd => by simp [reduceAux, hd]⟩
    · obtain ⟨j, hj⟩ := ih (i + 1) hc
      exact ⟨j, fun d hd => by simp [reduceAux, hj d hd]⟩

theorem mem_head_cases {j : ℕ} {c d : Clause} (h : d ∈ head j c) :
    d ∈ gad j ∨ ∃ k, k < 3 ∧ d = cp j k c := by
  simp only [head, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr ⟨0, by omega, rfl⟩
  · exact Or.inr ⟨1, by omega, rfl⟩
  · exact Or.inr ⟨2, by omega, rfl⟩

theorem mem_reduceAux_cases {φ : Formula} :
    ∀ (i : ℕ) {d : Clause}, d ∈ reduceAux i φ →
      (∃ j, d ∈ gad j) ∨ ∃ c ∈ φ, ∃ j k, k < 3 ∧ d = cp j k c := by
  induction φ with
  | nil => intro i d hd; simp [reduceAux] at hd
  | cons e es ih =>
    intro i d hd
    simp only [reduceAux, List.mem_append] at hd
    rcases hd with hd | hd
    · rcases mem_head_cases hd with h | ⟨k, hk, rfl⟩
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨e, by simp, _, k, hk, rfl⟩
    · rcases ih (i + 1) hd with h | ⟨c, hc, j, k, hk, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, by simp [hc], j, k, hk, rfl⟩

/-- A satisfying assignment of the 1-in-3 formula extends to the image. -/
theorem reduce_complete {φ : Formula} (h : φ.Satisfiable 1) : (reduce φ).Satisfiable 1 := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨extend σ, fun d hd => ?_⟩
  rcases mem_reduceAux_cases 0 hd with ⟨j, hj⟩ | ⟨c, hc, j, k, hk, rfl⟩
  · simp only [gad, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;>
      simp [Clause.trueCount, List.countP_cons, extend_gadVar]
  · have := hσ c hc
    simp only [Clause.trueCount, cp, List.countP_append, List.countP_map] at this ⊢
    have e : (extend σ ∘ srcVar k) = σ := by funext w; exact extend_srcVar σ k w
    rw [e, this]
    simp [List.countP_cons, extend_gadVar]

/-- A satisfying assignment of the image gives one of the 1-in-3 formula. -/
theorem reduce_sound {φ : Formula} (h : (reduce φ).Satisfiable 1) : φ.Satisfiable 1 := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨fun v => τ (srcVar 0 v), fun c hc => ?_⟩
  obtain ⟨j, hj⟩ := mem_reduceAux_of_mem 0 hc
  have hg : ∀ g ∈ gad j, g.trueCount τ = 1 :=
    fun g hg => hτ g (hj g (by simp [head, hg]))
  obtain ⟨h2, -, -⟩ := gad_forces_false τ j hg
  have := hτ (cp j 0 c) (hj _ (by simp [head]))
  simp only [Clause.trueCount, cp, List.countP_append, List.countP_map] at this ⊢
  simpa [Function.comp_def, h2] using this

end Patricia
