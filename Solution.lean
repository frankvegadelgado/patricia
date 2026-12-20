module

public import Patricia

public section

namespace Patricia.Public

theorem satCount_reduceClauses (assignment : Variable → Bool) (edges : List Edge) :
    satCount assignment (reduceClauses edges) = edges.length + cutSize assignment edges :=
  Patricia.satCount_reduceClauses assignment edges

theorem reduce_correct (k : ℕ) (edges : List Edge) :
    (∃ side : Variable → Bool, k ≤ cutSize side edges) ↔
      ∃ assignment : Variable → Bool,
        edges.length + k ≤ satCount assignment (reduceClauses edges) :=
  Patricia.reduce_correct k edges

theorem reduceBits_iff (bits : List Bool) :
    bits ∈ maxCutLang ↔ reduceBits bits ∈ edgeClauseLang :=
  Patricia.reduceBits_iff bits

theorem p_eq_np (hcomp : CompPolyTime) (hc : CompPolyTimeBool) (hsub : PSubNP)
    (hNPC : SourceNPComplete) (hR : ReductionPolyTime) (hP : InP edgeClauseLang) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} :=
  Patricia.p_eq_np hcomp hc hsub hNPC hR hP

theorem bipartite_lp_integral {V : Type} [Fintype V] (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x) :
    ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
      ∑ v, w v * (if y v then (1:ℝ) else 0) ≤ ∑ v, w v * x v :=
  Patricia.bipartite_lp_integral N I side hb w x hx

theorem bipartite_lp_optimal_integral {V : Type} [Fintype V] (N I : V → V → Prop)
    (side : V → Bool) (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x)
    (hopt : ∀ x' : V → ℝ, BipFeasible N I x' → ∑ v, w v * x v ≤ ∑ v, w v * x' v) :
    ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
      ∑ v, w v * (if y v then (1:ℝ) else 0) = ∑ v, w v * x v :=
  Patricia.bipartite_lp_optimal_integral N I side hb w x hx hopt

theorem gadget_iff_cut {V ι : Type} [Fintype ι] (tail head : ι → V)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e) (k : ℕ) :
    (∃ a b c : ι → Bool, GadgetFeasible tail head a b c ∧ gadgetCost a b c ≤ k) ↔
      ∃ σ : V → Bool, 3 * Fintype.card ι ≤ k + cutCount tail head σ :=
  Patricia.gadget_iff_cut tail head hin hout k

end Patricia.Public
