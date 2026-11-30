import Definitions.Def_Foundations_PrimeShamirTapeSchemes
import Definitions.Def_Foundations_LinearSigma_Exact

/-! A concrete obstruction to exact realization of the CPA and GS corrupt-view
initialization. In two-of-two Shamir over F₃, party one receives a uniform
ternary symbol even when the reduction shares the known secret zero. -/
namespace Foundations.ThresholdSetupExactBarrier
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF PrimeShamirTapeSchemes

def params : Shamir.Params (ZMod 3) (Fin 2) :=
  PrimeShamir.params (t := 2) (by decide) (by decide) (by decide)

theorem first (r : Fin 1 → ZMod 3) : Shamir.share params r 0 0=r 0 := by
  apply (shamir_eval params (0:Fin 2) r 0).symm.trans
  change (1:ZMod 3)*0 + (∑ j : Fin 1, (1:ZMod 3)^(j.val+1)*r j)=r 0
  simp

theorem no_exact (M : Machine) (input : List Bool) (readFirst : List Bool → ZMod 3) :
    (M.run input).map readFirst ≠
      (uniformOfFintype (Fin 1 → ZMod 3)).map (fun r => Shamir.share params r 0 0) := by
  intro he
  have hu := uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) (ZMod 3))
  have hM : (M.run input).map readFirst = uniformOfFintype (ZMod 3) := by
    rw [he]
    calc
      _ = (uniformOfFintype (Fin 1 → ZMod 3)).map (fun r => r 0) := congrArg (fun f : (Fin 1 → ZMod 3) → ZMod 3 => (uniformOfFintype (Fin 1 → ZMod 3)).map f) (funext first)
      _ = _ := hu
  let e := (ZMod.finEquiv 3).toEquiv.symm
  have h := congrArg (fun μ : PMF (ZMod 3) => μ.map e) hM
  rw [PMF.map_comp,uniformOfFintype_map_equiv e] at h
  exact (LinearSigma.finite_clock_obstruction M input (e ∘ readFirst)).1 h

end Foundations.ThresholdSetupExactBarrier
