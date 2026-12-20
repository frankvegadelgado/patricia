module

public import Patricia

public section

namespace Patricia.Public

theorem p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP) (hNPC : SourceNPComplete)
    (hred : ReducesToBipCover) (hP : BipCoverInP) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} :=
  Patricia.p_eq_np hc hsub hNPC hred hP

end Patricia.Public
