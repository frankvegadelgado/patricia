module

public import Patricia

public section

namespace Patricia.Public

theorem clauseGadget_iff (v1 v2 v3 : Bool) :
    clauseGadget v1 v2 v3 = true ↔ count3 (gx v1 v2) (gy v1 v3) (gz v2 v3) = 1 :=
  Patricia.clauseGadget_iff v1 v2 v3

theorem clauseGadget_complete (a b c : Bool) (h : count3 a b c = 1) :
    ∃ v1 v2 v3 : Bool, clauseGadget v1 v2 v3 = true ∧
      gx v1 v2 = a ∧ gy v1 v3 = b ∧ gz v2 v3 = c :=
  Patricia.clauseGadget_complete a b c h

theorem p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP)
    (hNPC : SourceNPComplete) (hP : InP cubicOneInThreeSat) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} :=
  Patricia.p_eq_np hc hsub hNPC hP

end Patricia.Public
