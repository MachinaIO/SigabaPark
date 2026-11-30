import Definitions.Def_Foundations_FSInteractiveSound
import Definitions.Def_Foundations_FiatShamirROMVerifierLaw

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem Foundations.FSInteractiveSound.bits_uniform (h : ROM.Params) (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (I : Impl SigmaProtocol.sig) (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (hlen : h.outLen = p.chalLen)
    (sound : ∀ a : SigmaSoundness.Strategy R,
      (SigmaSoundness.game p I (PMF.pure a)).toOuterMeasure {true} ≤ 1/2^params.secBits)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) : ROMNIProof.Sound h R params J := by sorry
