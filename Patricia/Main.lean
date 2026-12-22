module

public import Patricia.Cubic

@[expose] public section

/-!
# The main theorem

For a cubic graph `G` with `n` vertices and the triangle graph of `G` with border weight `M` larger
than the weight of `F0`:

1. the minimum weight of an edge dominating set is `(n - ρ) / 3`, which is at least `n / 4`;
2. a 2-packing `J` with `ρ ≤ c |J|` gives an edge dominating set of weight at most `(4 - 1/c) / 3`
   times the minimum;
3. a maximal 2-packing gives the ratio `6/5`;
4. a 2-packing `J` with `ρ ≤ (15/8) |J|` gives the ratio `52/45`, and one with `ρ ≤ 2 |J|` gives
   the ratio `7/6`.
-/

namespace Patricia

theorem main_theorem {V : Type*} {R : V → V → Prop} [Fintype V] [DecidableEq V] [DecidableRel R]
    (hG : Cubic R) {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M) :
    ((∀ F : Finset (HEdge R), IsEDS F →
        ((Fintype.card V : ℚ) - pack R) / 3 ≤ edsWeight M F) ∧
      (∃ F : Finset (HEdge R), IsEDS F ∧
        edsWeight M F ≤ ((Fintype.card V : ℚ) - pack R) / 3) ∧
      (∀ F : Finset (HEdge R), IsEDS F → (Fintype.card V : ℚ) / 4 ≤ edsWeight M F)) ∧
    (∀ J : Finset V, IsPacking R J → ∀ c : ℚ, 1 ≤ c → (pack R : ℚ) ≤ c * J.card →
      ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge R), IsEDS F' →
          edsWeight M F ≤ (4 - 1 / c) / 3 * edsWeight M F') ∧
    (∀ J : Finset V, IsMaximalPacking R J →
      ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ 6 / 5 * edsWeight M F') ∧
    (∀ J : Finset V, IsPacking R J → (pack R : ℚ) ≤ 15 / 8 * J.card →
      ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ 52 / 45 * edsWeight M F') ∧
    (∀ J : Finset V, IsPacking R J → (pack R : ℚ) ≤ 2 * J.card →
      ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge R), IsEDS F' → edsWeight M F ≤ 7 / 6 * edsWeight M F') :=
  ⟨⟨(cubic_optimum_global hG hM0 hM).1, (cubic_optimum_global hG hM0 hM).2,
      fun _ hF => optimum_global_ge hG hM0 hM hF⟩,
    fun _ hJ _ hc hJc => approx_of_ratio hG hM0 hM hJ hc hJc,
    fun _ hJ => approx_maximal hG hM0 hM hJ,
    fun _ hJ hJc => approx_fifty_two_forty_fifths hG hM0 hM hJ hJc,
    fun _ hJ hJc => approx_seven_sixths hG hM0 hM hJ hJc⟩

end Patricia
