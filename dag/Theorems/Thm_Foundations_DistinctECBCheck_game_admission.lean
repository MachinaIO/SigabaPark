import Definitions.Def_Foundations_DistinctECBCheck

open Foundations SigabaNeo Cslib Foundations.DistinctECBAdmission Foundations.DistinctECB.Game

theorem Foundations.DistinctECBCheck.game_admission (n L T : ℕ) (hn : 0<n) (w : List Bool) (hw : w.length≤T) :
    (machine n L T).run w=PMF.pure [(check n L w).isSome] := by
  sorry
