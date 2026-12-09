import Definitions.Def_Foundations_DeterministicCounter

open Foundations DeterministicCounter

theorem solution (p : PRF.Params) (t : ℕ) (ht : t ≤ 2^p.inLen)
    (m : List Bool) (hm : m.length ≤ t*p.outLen) :
    oneTime p t ht m (PRF.idealFun p) = uniformWord m.length ∧
      ∀ pad : List Bool, OTP.xorWord (OTP.xorWord m pad) pad = m := by
  exact ⟨ideal_oneTime p t ht m hm, OTP.xorWord_xorWord_right m⟩
