import Definitions.Def_Foundations_BonehFranklinNoChallenge

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.NoChallenge
open SigabaNeo Cslib
open ROM (Word)

theorem Foundations.BonehFranklin.native_unchallenged_privacy_law (g : P) (p : IBE.Params) (C D : Components) (b c : Bool) (A : Machine 3)
    (z : Trace) (hz : ¬paired z.2.1) :
    privacyExp g p C b A z=privacyExp g p D c A z := by sorry
