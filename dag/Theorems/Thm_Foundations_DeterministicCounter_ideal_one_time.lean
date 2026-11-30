import Definitions.Def_Foundations_DeterministicCounter

open Foundations DeterministicCounter

theorem Foundations.DeterministicCounter.ideal_one_time (p : PRF.Params) (t : ℕ) (ht : t ≤ 2^p.inLen)
    (m : List Bool) (hm : m.length ≤ t*p.outLen) :
    oneTime p t ht m (PRF.idealFun p) = uniformWord m.length ∧
      ∀ pad : List Bool, OTP.xorWord (OTP.xorWord m pad) pad = m := by
  sorry
