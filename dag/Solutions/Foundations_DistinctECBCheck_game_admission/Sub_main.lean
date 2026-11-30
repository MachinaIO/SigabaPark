import Definitions.Def_Foundations_DistinctECBCheck

open Foundations SigabaNeo Cslib Foundations.DistinctECBAdmission Foundations.DistinctECB.Game

theorem solution (n L T : ℕ) (hn : 0<n) (w : List Bool) (hw : w.length≤T) :
    (machine n L T).run w=PMF.pure [(check n L w).isSome] := by
  exact DistinctECBCheck.machine_check n L T hn w hw
