module

public import Patricia.Reduction

@[expose] public section

/-!
# Cited results and the main theorem

Polynomial running time is not modelled, so the facts about Turing machines enter as explicit
hypotheses. Nothing is assumed as an axiom.

* `SourceNPComplete`: MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976).
* `ReductionPolyTime`: the reduction `reduceBits` is computable in polynomial time.
* `CompPolyTime`: the composition of two polynomial-time computable maps is polynomial-time
  computable.
* `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time
  decider is a polynomial-time decider.
* `PSubNP`: every language in P belongs to NP.
-/

namespace Patricia

/-- MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976). -/
def SourceNPComplete : Prop := NPComplete maxCutLang

/-- The map `reduceBits` is computable in polynomial time. -/
def ReductionPolyTime : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding reduceBits)

/-- Composition of two polynomial-time computable maps. -/
def CompPolyTime : Prop :=
  ∀ f g : Bits → Bits,
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding (g ∘ f))

/-- Composition of a polynomial-time map with a polynomial-time decider. -/
def CompPolyTimeBool : Prop :=
  ∀ (f : Bits → Bits) (g : Bits → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding (g ∘ f))

/-- Every language in P is in NP. -/
def PSubNP : Prop := ∀ language : Set Bits, InP language → InNP language

/-- If the monotone MAX-2SAT family `edgeClauseLang` created by the reduction is solvable in
polynomial time, then P = NP. -/
theorem p_eq_np (hcomp : CompPolyTime) (hc : CompPolyTimeBool) (hsub : PSubNP)
    (hNPC : SourceNPComplete) (hR : ReductionPolyTime) (hP : InP edgeClauseLang) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} := by
  ext L
  constructor
  · exact hsub L
  · intro hL
    obtain ⟨r, hr, hrp⟩ := hNPC.2 L hL
    obtain ⟨d, hd, hdp⟩ := hP
    have hrp' := hcomp r reduceBits hrp hR
    refine ⟨d ∘ (reduceBits ∘ r), fun i => ?_, hc _ d hrp' hdp⟩
    exact ((hd (reduceBits (r i))).trans (reduceBits_iff (r i)).symm).trans (hr i).symm

end Patricia
