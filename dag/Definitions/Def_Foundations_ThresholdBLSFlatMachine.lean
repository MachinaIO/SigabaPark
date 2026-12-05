import Definitions.Def_Foundations_ThresholdBLSInstalled

/-! For flat Shamir rows, one adaptive second-stage host handles the full randomized distribution of directions, offsets and public views. -/
namespace Foundations.ThresholdBLSFlatMachine
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSLocal
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSOracle (real)
open PrimeShamirTapeSchemes (pack)
variable {N : ℕ} (P : Certified.Params) {d : ℕ}
open ThresholdBLSInstalled (bound machine)
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))

theorem run {X : Type} (I : Machine) (A : Machine 2) (u r : X → Fin d → F P) (a : F P) (H : M → F P) (Q : ℕ)
    (μ : PMF X) (v : X → W)
    (setup : I.run (P.val.g2 a.val)=μ.map (fun x => privateRecord P mat (u x) (r x) (v x))) :
    (machine P N I A).runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H)) (P.val.g2 a.val) []=
      μ.bind fun x => A.runWith (real P code (fun ss => encodeTuple (List.ofFn ss)) (fun i => mat i (a,r x+a • u x)) H Q) (v x) [] := by
  have width : (P.val.g2 a.val).length=pointSize P := point_len ..
  rw [ThresholdBLSInstalled.machine,ThresholdBLSPairedHost.run,ThresholdBLSPrivateMachine.run _ _ _ _ _ _ _ width,setup,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  let c := pack (k P) (ThresholdBLSEmbedding.slope P mat (u x))
  let b := pack (k P) (ThresholdBLSEmbedding.offset P mat (r x))
  have mem : privateRecord P mat (u x) (r x) (v x)∈(I.run (P.val.g2 a.val)).support := by
    rw [setup]; exact (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩
  have len := MLoop.length_le_time_of_mem_run _ _ _ mem
  have le : c.length≤I.time ∧ b.length≤I.time ∧ (v x).length≤I.time := by
    change (encodeTuple [c,b,v x]).length≤I.time at len
    simp [GGM.length_encodeTuple'] at len;omega
  have h := ThresholdBLSViewPort.decode I.time [] c b (v x) le.1 le.2.1 le.2.2
  simp only [Function.comp_apply]
  rw [show ThresholdBLSViewPort.result I.time [] (privateRecord P mat (u x) (r x) (v x))=v x from h]
  apply congrArg (fun oracle => A.runWith oracle (v x) [])
  funext z log
  exact ThresholdBLSLocal.handler P code mat (u x) (r x) a H Q _ _ (by unfold bound;omega) (len.trans (by unfold bound;omega)) z log

end Foundations.ThresholdBLSFlatMachine
