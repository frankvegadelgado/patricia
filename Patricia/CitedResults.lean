module

public import Patricia.Semantics

@[expose] public section

/-!
# Cited results and the main theorem

Polynomial running time is not modelled, so the facts about Turing machines enter as explicit
hypotheses. Nothing is assumed as an axiom.

* `SourceNPComplete`: MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976).
* `ReducesToBipCover`: MAX-CUT reduces in polynomial time to unconstrained maximum-weight vertex cover with
  independence edges on bipartite graphs.
* `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time
  decider is a polynomial-time decider.
* `PSubNP`: every language in P belongs to NP.
* `BipCoverInP`: unconstrained maximum-weight vertex cover with independence edges on bipartite graphs is solvable
  in polynomial time (Theorem `thm:bipP` of the paper, by a minimum cut, Ford and Fulkerson 1962, Picard 1976).
-/

namespace Patricia

/-- MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976). -/
def SourceNPComplete : Prop := NPComplete maxCutLang

/-- Hypothesis: MAX-CUT reduces in polynomial time to unconstrained maximum-weight vertex cover with
independence edges on bipartite graphs. -/
def ReducesToBipCover : Prop := PolyTimeManyOneReduces maxCutLang bipCoverLang

/-- Composition of a polynomial-time map with a polynomial-time decider. -/
def CompPolyTimeBool : Prop :=
  ∀ (f : Bits → Bits) (g : Bits → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding (g ∘ f))

/-- Every language in P belongs to NP. -/
def PSubNP : Prop := ∀ language : Set Bits, InP language → InNP language

/-- Unconstrained maximum-weight vertex cover with independence edges on bipartite graphs is solvable in
polynomial time. -/
def BipCoverInP : Prop := InP bipCoverLang

/-- If MAX-CUT reduces in polynomial time to unconstrained maximum-weight vertex cover with independence edges
on bipartite graphs, and that problem is solvable in polynomial time, then P = NP. -/
theorem p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP) (hNPC : SourceNPComplete)
    (hred : ReducesToBipCover) (hP : BipCoverInP) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} := by
  ext L
  constructor
  · exact hsub L
  · intro hL
    obtain ⟨r, hr, hrp⟩ := hNPC.2 L hL
    obtain ⟨s, hs, hsp⟩ := hred
    obtain ⟨d, hd, hdp⟩ := hP
    exact ⟨(d ∘ s) ∘ r, fun i => (hd (s (r i))).trans ((hs (r i)).symm.trans (hr i).symm),
      hc r (d ∘ s) hrp (hc s d hsp hdp)⟩

end Patricia
