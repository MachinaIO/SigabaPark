import Definitions.Def_Foundations_FinalBlockMaskTape

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib EncodedPRFForward
open Foundations.FinalBlockMaskTape

theorem solution (k pre a : W) (h : a.length=k.length) :
    code k (pre++a) = pre ++ OTP.xorWord a k := by
  exact Foundations.FinalBlockMaskTape.mask_last k pre a h
