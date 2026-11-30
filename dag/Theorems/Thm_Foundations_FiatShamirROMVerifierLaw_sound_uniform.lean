import Definitions.Def_Foundations_FiatShamirROMVerifierLaw

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem Foundations.FiatShamirROMVerifierLaw.sound_uniform (h : ROM.Params) (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (I : Impl SigmaProtocol.sig) (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (hlen : h.outLen = p.chalLen) (bits : params.secBits = p.chalLen)
    (ss : SigmaProtocol.SpecialSound R p I) (law : FiatShamirROMVerifierLaw.Law h R p I params J) :
    ROMNIProof.Sound h R params J := by sorry
