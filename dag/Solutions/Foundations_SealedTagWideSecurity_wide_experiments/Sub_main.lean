import Definitions.Def_Foundations_SealedTagWideSecurity

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagSwitch
open Foundations.SealedTagWideSecurity

theorem solution (s k v d L m : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k (v+d) m) I)
    (hl : L≤2^d) (A : Machine 1) (x : W) :
    let p := params s k (v+d) m
    let M := observer v d L m hl A x
    let game := play v d L m hl A x
    PRF.prfExp p (PRF.realFun p I) M=(keyed s k (v+d) m I).bind game ∧
    PRF.prfExp p (PRF.idealFun p) M=(uniformOfFintype _).bind game := by
  exact SealedTagWideSecurity.experiments s k v d L m I hf hl A x
