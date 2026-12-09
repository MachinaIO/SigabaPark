import Definitions.Def_Foundations_ThresholdBLSLocal
import Definitions.Def_Foundations_ThresholdBLSPrivateMachine

/-! The ordinary BLS machine runs setup, releases the public view, and services an adaptive client
while keeping the private row coefficients in the relay. -/
namespace Foundations.ThresholdBLSInstalled
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSLocal
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSOracle (real)
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N d : ℕ}
def bound (I : Machine) := I.time+cap P
noncomputable def machine (N : ℕ) (I : Machine) (A : Machine 2) :=
  ThresholdBLSPairedHost.machine (ThresholdBLSPrivateMachine.machine I (procs P N (bound P I)) A (pointSize P) (cap P)) (g1Width P)

variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))

theorem run (I : Machine) (A : Machine 2) (u : Fin d → F P) (a : F P) (H : M → F P) (Q : ℕ)
    (μ : PMF (Fin d → F P)) (v : (Fin d → F P) → W)
    (setup : I.run (P.val.g2 a.val)=μ.map (fun r => privateRecord P mat u r (v r))) :
    (machine P N I A).runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H)) (P.val.g2 a.val) []=
      μ.bind fun r => A.runWith (real P code (fun ss => encodeTuple (List.ofFn ss)) (fun i => mat i (a,r+a • u)) H Q) (v r) [] := by
  have width : (P.val.g2 a.val).length=pointSize P := point_len ..
  rw [machine,ThresholdBLSPairedHost.run,ThresholdBLSPrivateMachine.run _ _ _ _ _ _ _ width,setup,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  let c := pack (k P) (ThresholdBLSEmbedding.slope P mat u)
  let b := pack (k P) (ThresholdBLSEmbedding.offset P mat r)
  have mem : privateRecord P mat u r (v r)∈(I.run (P.val.g2 a.val)).support := by
    rw [setup]; exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
  have len := MLoop.length_le_time_of_mem_run _ _ _ mem
  have le : c.length≤I.time ∧ b.length≤I.time ∧ (v r).length≤I.time := by
    change (encodeTuple [c,b,v r]).length≤I.time at len
    simp [GGM.length_encodeTuple'] at len;omega
  have h := ThresholdBLSViewPort.decode I.time [] c b (v r) le.1 le.2.1 le.2.2
  simp only [Function.comp_apply]
  rw [show ThresholdBLSViewPort.result I.time [] (privateRecord P mat u r (v r))=v r from h]
  apply congrArg (fun oracle => A.runWith oracle (v r) [])
  funext z log
  exact handler P code mat u r a H Q _ _ (by unfold bound;omega) (len.trans (by unfold bound;omega)) z log

end Foundations.ThresholdBLSInstalled
