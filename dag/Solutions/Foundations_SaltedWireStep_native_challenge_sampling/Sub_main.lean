import Definitions.Def_Foundations_SaltedWireStep

open Foundations Foundations.SaltedWireStep SigabaNeo Cslib SaltedTargetRelay

theorem solution (p : TCRHash.Params) (j : ℕ) (l : Log) (m : W) (legal : TCRHash.IsMsg p m) (f : ℕ) :
    response p ((schedule j l.length (f+1)).headD false) m l[j]? =
      (uniformWord p.keyLen).map fun r => (r,(l++[(m,r)])[j]?) := by
  exact Foundations.SaltedWireStep.sample p j l m legal f
