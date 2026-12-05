import Definitions.Def_Foundations_SaltCollisionReduction

open Foundations Foundations.SaltCollisionReduction SigabaNeo Cslib Cslib.Probability.PMF

theorem solution (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params)
    (s : Impl Signature.sig) (A : Machine 1) (Q : ℕ) [NeZero Q] :
    SaltedTargetGame.game p h (SaltedKeyGame.challenger p h b s A Q) =
      (Signature.keyGen b s).bind fun k => (uniformOfFintype (Fin Q)).bind
        fun j => TCRHash.tcrExp p h (attack p h b s k A Q j.val) := by
  exact Foundations.SaltCollisionReduction.averaged p h b s A Q
