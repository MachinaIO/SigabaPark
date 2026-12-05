import Definitions.Def_Foundations_NoncePadConcreteBound

open SigabaNeo Cslib Foundations
open Foundations.NoncePadConcreteBound

theorem solution (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ)
    (H : Impl UHF.sig) (F : Impl PRF.sig) (wf : PRF.WellFormed f F)
    (duf : UHF.EpsDUF (CarterWegman.dufParams (NonceTagSecurity.base bits h f lens) f h eps) H)
    (nonneg : 0≤eps) (A : Machine 1) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    let D := NoncePadFiltered.machine p f h eps H A
    prob (NonceMAC.forgeExp m (NonceTagMachine.system p f h eps H F) A) (·=true) ≤
      |outputsOne (PRF.prfExp f (PRF.realFun f F) D)-outputsOne (PRF.prfExp f (PRF.idealFun f) D)|+
        max (eps:ℝ) (1/((2^f.outLen:ℕ):ℝ)) := by
  exact Foundations.NoncePadConcreteBound.security bits h f lens eps H F wf duf nonneg A
