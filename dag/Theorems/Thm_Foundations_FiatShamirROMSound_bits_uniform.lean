import Definitions.Def_Foundations_FiatShamirROMSound

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem Foundations.FiatShamirROMSound.bits_uniform (h : ROM.Params) (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (I : Impl SigmaProtocol.sig) (len : h.outLen = p.chalLen) (ss : SigmaProtocol.SpecialSound R p I)
    (A : Machine 1) (input : ROM.Word) :
    WinBits p.chalLen A.cost (prob (FiatShamirROMSound.execution h A input)
      (fun r => FiatShamirROMSound.forgery h R p I r.1)) := by sorry
