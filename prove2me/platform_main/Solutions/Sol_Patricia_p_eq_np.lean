-- Generated from the patricia repository: Solution
import Mathlib
import Definitions.Def_Patricia_Cited_Defs

open Patricia in
theorem solution (hc : CompPolyTimeBool) (hsub : PSubNP) (hNPC : SourceNPComplete)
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
