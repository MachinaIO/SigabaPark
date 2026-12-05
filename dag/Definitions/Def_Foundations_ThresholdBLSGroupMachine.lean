import Definitions.Def_Foundations_ThresholdBLSGroupHost

/-! A common adaptive second-stage machine handles grouped rows after a randomized installation, with the direction and offsets determined by that installation. -/
namespace Foundations.ThresholdBLSGroupMachine
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSLocal
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSOracle (real)
open PrimeShamirTapeSchemes (pack)
open ThresholdBLSGroupReply (row)
variable {N : ℕ} (counts : Fin N → ℕ) (P : Certified.Params) {d : ℕ}
open ThresholdBLSInstalled (bound)
noncomputable def machine (I : Machine) (A : Machine 2) :=
  ThresholdBLSPairedHost.machine (ThresholdBLSPrivateMachine.machine I (ThresholdBLSGroupHost.procs counts P (bound P I)) A (pointSize P) (cap P)) (g1Width P)

variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (mat : ThresholdBLSSelection.Row counts → ThresholdSpanSharing.Form (F P) (Fin d → F P))

theorem run {X : Type} (I : Machine) (A : Machine 2) (u r : X → Fin d → F P) (a : F P) (H : M → F P) (Q : ℕ)
    (μ : PMF X) (v : X → W)
    (setup : I.run (P.val.g2 a.val)=μ.map (fun x => privateRecord P (mat ∘ row counts) (u x) (r x) (v x))) :
    (machine counts P I A).runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H)) (P.val.g2 a.val) []=
      μ.bind fun x => A.runWith (real P code (ThresholdBLSSelection.grouped counts) (fun i => mat i (a,r x+a • u x)) H Q) (v x) [] := by
  have width : (P.val.g2 a.val).length=pointSize P := point_len ..
  rw [machine,ThresholdBLSPairedHost.run,ThresholdBLSPrivateMachine.run _ _ _ _ _ _ _ width,setup,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  let c := pack (k P) (ThresholdBLSEmbedding.slope P (mat ∘ row counts) (u x))
  let b := pack (k P) (ThresholdBLSEmbedding.offset P (mat ∘ row counts) (r x))
  have mem : privateRecord P (mat ∘ row counts) (u x) (r x) (v x)∈(I.run (P.val.g2 a.val)).support := by
    rw [setup]; exact (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩
  have len := MLoop.length_le_time_of_mem_run _ _ _ mem
  have le : c.length≤I.time ∧ b.length≤I.time ∧ (v x).length≤I.time := by
    change (encodeTuple [c,b,v x]).length≤I.time at len
    simp [GGM.length_encodeTuple'] at len;omega
  have h := ThresholdBLSViewPort.decode I.time [] c b (v x) le.1 le.2.1 le.2.2
  simp only [Function.comp_apply]
  rw [show ThresholdBLSViewPort.result I.time [] (privateRecord P (mat ∘ row counts) (u x) (r x) (v x))=v x from h]
  apply congrArg (fun oracle => A.runWith oracle (v x) [])
  funext z log
  exact ThresholdBLSGroupHost.handler counts P code mat (u x) (r x) a H Q _ _ (by unfold bound;omega) (len.trans (by unfold bound;omega)) z log

end Foundations.ThresholdBLSGroupMachine
