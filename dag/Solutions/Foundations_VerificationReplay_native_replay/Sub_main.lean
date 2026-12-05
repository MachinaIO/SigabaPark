import Definitions.Def_Foundations_VerificationReplay

open Foundations
open SigabaNeo Cslib
open Foundations.VerificationReplay

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) :
    MAC.vqExp p I A = (uniformWord p.keyLen).bind fun k =>
      (A.runWith (oracle (step p I k) true) (MAC.paramsWord p) ([],false)).map fun z => z.2.2 := by
  exact Foundations.VerificationReplay.law p I A
