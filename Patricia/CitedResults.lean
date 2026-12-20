module

public import Patricia.Semantics

@[expose] public section

/-!
# Cited results and the main theorem

Polynomial running time is not modelled, so the facts about Turing machines enter as explicit
hypotheses. Nothing is assumed as an axiom.

* `SourceNPComplete`: cubic monotone 1-in-3 SAT is NP-complete (Schaefer 1978 for 1-in-3 SAT;
  Moore and Robson 2001 for the cubic restriction).
* `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time
  decider is a polynomial-time decider.
* `PSubNP`: every language in P belongs to NP.
-/

namespace Patricia

/-- Cubic monotone 1-in-3 SAT is NP-complete (Schaefer 1978; Moore and Robson 2001). -/
def SourceNPComplete : Prop := NPComplete cubicOneInThreeSat

/-- Composition of a polynomial-time map with a polynomial-time decider. -/
def CompPolyTimeBool : Prop :=
  ∀ (f : Bits → Bits) (g : Bits → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding (g ∘ f))

/-- Every language in P is in NP. -/
def PSubNP : Prop := ∀ language : Set Bits, InP language → InNP language

/-- If cubic monotone 1-in-3 SAT is NP-complete and in P, then P = NP. -/
theorem p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP)
    (hNPC : SourceNPComplete) (hP : InP cubicOneInThreeSat) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} := by
  ext L
  constructor
  · exact hsub L
  · intro hL
    obtain ⟨r, hr, hrp⟩ := hNPC.2 L hL
    obtain ⟨d, hd, hdp⟩ := hP
    refine ⟨d ∘ r, fun i => ?_, hc r d hrp hdp⟩
    exact ((hd (r i)).trans (hr i).symm)

end Patricia
