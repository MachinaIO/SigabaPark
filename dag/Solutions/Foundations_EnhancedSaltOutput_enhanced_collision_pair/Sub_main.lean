import Definitions.Def_Foundations_EnhancedSaltOutput

open Foundations Foundations.EnhancedSaltOutput SigabaNeo
open Foundations.SaltedTargetRelay (W)

theorem solution (b : ℕ) (w : W) (h : w.length≤b) :
    (machine b).run w=PMF.pure (encodeTuple [(SaltedRawSecurity.pick w).2.1,(SaltedRawSecurity.pick w).1]) := by
  exact Foundations.EnhancedSaltOutput.law b w h
