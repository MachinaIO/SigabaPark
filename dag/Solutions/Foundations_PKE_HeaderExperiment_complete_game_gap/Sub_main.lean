import Definitions.Def_Foundations_PKEHeaderExperiment

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderExperiment Foundations.PKE.HeaderRelay
open scoped ENNReal

theorem solution (p src : Params) (I : Impl sig) (D : ℕ) (h : Domain p src D) (hc : Correct src I)
    (single : Bool) (A : Machine 2) :
    |outputsOne (game p src I D single false A) - outputsOne (game p src I D single true A)| =
    |outputsOne (relay p src I D single false A) - outputsOne (relay p src I D single true A)| := by
  exact Foundations.PKE.HeaderExperiment.advantage p src I D h hc single A
