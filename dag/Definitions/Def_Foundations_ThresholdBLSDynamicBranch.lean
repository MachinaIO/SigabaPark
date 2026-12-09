import Definitions.Def_Foundations_ThresholdBLSDynamicTail
import Definitions.Def_Foundations_ThresholdBLSAccountBranch

/-! Transfer a successful runtime-sized accountable roster through the cap-sized final correction machine. -/
namespace Foundations.ThresholdBLSDynamicBranch
open SigabaNeo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSAccountWin
open ThresholdBLSAccountPorts (limit inputCap)
open Probability.PMF ThresholdBLSEvent
variable (P : Certified.Params) {N : ℕ} {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

theorem terminal (C : ℕ) (hn : N≤C) (a : Fin N → F P) (v : Fin N) (t Q B K : ℕ) (H : M → F P)
    (raw view : W) (log : List M)
    (win : ThresholdBLSFraming.won P v t a H (ThresholdBLSAccountSource.output code N raw,log))
    (hq : raw.length ≤ ThresholdBLSAccountPorts.inputCap B)
    (hk : 2*g1Width P+4*raw.length+4*(record P a v view).length+6≤K) :
    let o := ThresholdBLSAccountSource.output code N raw
    let O := BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H)
    ThresholdBLSAccountPorts.terminal B (g1Width P) (ThresholdBLSDynamicTail.tail P C K).M O raw
      (record P a v view) log=PMF.pure (encodeTuple [code o.1,sign P (a v) (H o.1)],([]:W),log) := by
  intro o O
  have hraw := ThresholdBLSAccountCandidate.wire code v raw win.2.1
  change raw=encodeTuple [code o.1,List.ofFn (fun i : Fin N => decide (i∈o.2.1)),o.2.2] at hraw
  have msg : (ThresholdBLSAccountWires.message (ThresholdBLSAccountPorts.inputCap B)).M.run raw=PMF.pure (code o.1) := by
    rw [hraw]
    exact ThresholdBLSAccountWires.message_run _ _ _ _ (hraw ▸ hq)
  have hh : O (1,code o.1) log=PMF.pure (encode P (H o.1),log) := by
    simp [O,BLSForgery.handler,decode,Function.comp_def,ThresholdBLSLinear.scalar,encode]
  have len := g1_len P (H o.1)
  have fit : (encodeTuple [encode P (H o.1),encodeTuple [raw,record P a v view]]).length≤K := by
    simp [GGM.length_encodeTuple',len] at *;omega
  have tail := ThresholdBLSDynamicTail.tail_run P C K hn a v o.2.1 t (H o.1) (code o.1) o.2.2 view win.2.2 win.2.1
  rw [ThresholdBLSAccountPorts.terminal,msg,PMF.pure_bind,hh,PMF.pure_bind,List.take_of_length_le len.le]
  have good : (ThresholdBLSDynamicTail.tail P C K).M.run
      (encodeTuple [encode P (H o.1),encodeTuple [raw,record P a v view]])=PMF.pure (encodeTuple [code o.1,sign P (a v) (H o.1)]) := by
    rw [hraw] at fit ⊢
    exact tail fit
  rw [good,PMF.pure_map]

open Classical in
theorem bound (C : ℕ) (hn : N≤C) (A : Machine 2) (a : Fin N → F P) (v : Fin N) (t : ℕ) (view : W)
    (H : M → F P) (Q B K : ℕ) (hc : A.time ≤ inputCap B)
    (hk : 2*g1Width P+4*A.time+4*(record P a v view).length+6≤K) :
    let O := BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H)
    let μ := A.runWith O view []
    prob (μ.map fun z => decide (ThresholdBLSFraming.won P v t a H (ThresholdBLSAccountSource.output code N z.1,z.2))) (·=true) ≤
      prob (μ.bind fun z => (ThresholdBLSAccountPorts.terminal B (g1Width P) (ThresholdBLSDynamicTail.tail P C K).M O z.1 (record P a v view) z.2).map
        fun y => BLSForgery.finish P code (scalar P (a v)) (scalar P ∘ H) y.1 y.2.2) (BLSMarking.eligible Q) := by
  classical
  intro O μ
  simp only [prob,PMF.toOuterMeasure_map_apply,Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq]
  apply lift_win
  rintro ⟨raw,log⟩ hm yes
  have len := A.machine.length_output_runOracle_le O A.time view raw [] log hm
  have quota := ThresholdBLSQuota.ledger P code Q (scalar P (a v)) (scalar P ∘ H) _ _ _ hm
  let m := (ThresholdBLSAccountSource.output code N raw).1
  have fin := ThresholdBLSDynamicBranch.terminal P code C hn a v t Q B K H raw view log yes (len.trans hc) (by omega)
  refine ⟨_,?_,eligible P code (a v) H m log Q yes.1 quota⟩
  rw [show ThresholdBLSAccountPorts.terminal B (g1Width P) _ O raw (record P a v view) log=_ from fin,PMF.pure_map]

end Foundations.ThresholdBLSDynamicBranch
