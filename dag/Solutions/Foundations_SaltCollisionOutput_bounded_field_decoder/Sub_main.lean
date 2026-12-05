import Definitions.Def_Foundations_SaltCollisionOutput

open Foundations Foundations.SaltCollisionOutput SigabaNeo TDFExchange
open Foundations.SaltedTargetRelay (W)

theorem solution (b : ℕ) (first : Bool) (w : W) (hw : w.length≤b) :
    (router (route b first).block).run w = PMF.pure (field first w) := by
  exact Foundations.SaltCollisionOutput.law b first w hw
