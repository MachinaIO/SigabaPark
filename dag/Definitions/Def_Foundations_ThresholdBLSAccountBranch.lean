import Definitions.Def_Foundations_ThresholdBLSAccountWin
import Definitions.Def_Foundations_ThresholdBLSEvent

/-! Pointwise transfer of a framing event with concrete message, roster, state and oracle widths. -/
namespace Foundations.ThresholdBLSAccountBranch
open SigabaNeo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSAccountWin
open ThresholdBLSAccountPorts (limit terminal inputCap)
open Probability.PMF ThresholdBLSEvent
variable (P : Certified.Params) {N : ℕ} {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)


open Classical in
theorem bound (A : Machine 2) (a : Fin N → F P) (v : Fin N) (t : ℕ) (view : W)
    (H : M → F P) (Q B K : ℕ) (hc : A.time ≤ inputCap B)
    (hk : 2*g1Width P+4*A.time+4*(record P a v view).length+6≤K) :
    let O := BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H)
    let μ := A.runWith O view []
    prob (μ.map fun z => decide (ThresholdBLSFraming.won P v t a H (ThresholdBLSAccountSource.output code N z.1,z.2))) (·=true) ≤
      prob (μ.bind fun z => (terminal B (g1Width P) (ThresholdBLSAccountFinish.tail P N K).M O z.1 (record P a v view) z.2).map
        fun y => BLSForgery.finish P code (scalar P (a v)) (scalar P ∘ H) y.1 y.2.2) (BLSMarking.eligible Q) := by
  classical
  intro O μ
  simp only [prob,PMF.toOuterMeasure_map_apply,Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq]
  apply lift_win
  rintro ⟨raw,log⟩ hm yes
  have len := A.machine.length_output_runOracle_le O A.time view raw [] log hm
  have quota := ThresholdBLSQuota.ledger P code Q (scalar P (a v)) (scalar P ∘ H) _ _ _ hm
  let m := (ThresholdBLSAccountSource.output code N raw).1
  have fin := ThresholdBLSAccountWin.terminal P code a v t Q B K H raw view log yes (len.trans hc) (by omega)
  refine ⟨_,?_,eligible P code (a v) H m log Q yes.1 quota⟩
  rw [show terminal B (g1Width P) _ O raw (record P a v view) log=_ from fin,PMF.pure_map]

end Foundations.ThresholdBLSAccountBranch
