-- Generated from the patricia repository: Theorems stub
import Mathlib
import Definitions.Def_Patricia_Cited_Defs
open Patricia

theorem Patricia.p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP) (hNPC : SourceNPComplete)
    (hred : ReducesToBipCover) (hP : BipCoverInP) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} := by sorry
