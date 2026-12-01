import Definitions.Def_Foundations_ThresholdBLSAccountBranch

/-! The physical accountable machine dominates the source framing event over the same randomized roster and initial view. -/
namespace Foundations.ThresholdBLSAccountGame
open SigabaNeo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSAccountWin
open ThresholdBLSAccountPorts (limit terminal inputCap)
open Probability.PMF ThresholdBLSEvent
variable (P : Certified.Params) {N : ℕ} {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

def budget (I : Machine) (A : Machine 2) := 2*g1Width P+4*A.time+4*I.time+6
noncomputable def finish (I : Machine) (A : Machine 2) (N : ℕ) := (ThresholdBLSAccountFinish.tail P N (budget P I A)).M
noncomputable def machine (I : Machine) (A : Machine 2) (N : ℕ) := ThresholdBLSAccountMachine.machine I (finish P I A N)
  A (ThresholdBLSTwistPorts.pointSize P) (g1Width P)

open Classical in
theorem bound {X : Type} (I : Machine) (A : Machine 2) (μ : PMF X) (v : X → Fin N) (t : X → ℕ)
    (a : X → Fin N → F P) (view : X → W) (k : F P) (H : M → F P) (Q : ℕ)
    (key : ∀ x,a x (v x)=k)
    (setup : I.run (P.val.g2 k.val)=μ.map (fun x => record P (a x) (v x) (view x))) :
    let O := BLSForgery.handler P code Q (scalar P k) (scalar P ∘ H)
    let src := μ.bind fun x => (A.runWith O (view x) []).map (fun z => decide
      (ThresholdBLSFraming.won P (v x) (t x) (a x) H (ThresholdBLSAccountSource.output code N z.1,z.2)))
    let dst := ((machine P I A N).runWith O (P.val.g2 k.val) []).map
      (fun z => BLSForgery.finish P code (scalar P k) (scalar P ∘ H) z.1 z.2)
    prob src (·=true) ≤ prob dst (BLSMarking.eligible Q) := by
  classical
  intro O src dst
  let E := finish P I A N
  let D := ThresholdBLSAccountMachine.driver I E A (ThresholdBLSTwistPorts.pointSize P)
  let B := limit I E D.time (g1Width P)
  have capA : A.time≤B := by
    have eq : D.time=InSubmit.subTime (ThresholdBLSTwistPorts.pointSize P) (0+(A.time+1+(E.time+2)+1)) := rfl
    unfold B limit
    rw [eq]
    unfold InSubmit.subTime;omega
  have joint := ThresholdBLSAccountMachine.run I E A (ThresholdBLSTwistPorts.pointSize P) (g1Width P) O
    (P.val.g2 k.val) (ThresholdBLSTwistPorts.point_len ..) []
  dsimp only at joint
  rw [show ThresholdBLSAccountMachine.capped O (g1Width P)=O from cap_host P code k H Q,setup,PMF.bind_map] at joint
  unfold src dst
  rw [show (machine P I A N).runWith O _ []=_ from joint,PMF.map_bind]
  apply bind_mono
  intro x hx
  let st := record P (a x) (v x) (view x)
  have hm : st∈(I.run (P.val.g2 k.val)).support := by rw [setup];exact (PMF.mem_support_map_iff ..).2 ⟨x,hx,rfl⟩
  have hs := MLoop.length_le_time_of_mem_run _ _ _ hm
  let known := SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) (ThresholdBLSFraming.leak P (v x) (a x))
  have ls : known.length≤I.time ∧ (view x).length≤I.time := by
    change (encodeTuple [[],known,view x]).length≤I.time at hs
    simp [GGM.length_encodeTuple'] at hs;omega
  have project := ThresholdBLSViewPort.decode I.time [] [] known (view x) (by simp) ls.1 ls.2
  change ThresholdBLSViewPort.result I.time [] st=view x at project
  change prob ((A.runWith O (view x) []).map _) _≤prob (((A.runWith O (ThresholdBLSViewPort.result I.time [] st) []).bind _).map _) _
  rw [project,PMF.map_bind]
  have hb := ThresholdBLSAccountBranch.bound P code A (a x) (v x) (t x) (view x) H Q B (budget P I A)
    (by unfold inputCap;omega) (by unfold budget;change (record P (a x) (v x) (view x)).length≤I.time at hs;omega)
  rw [key x] at hb
  simpa only [PMF.map_comp,Function.comp_def,O,E,finish,B,D,st] using hb

end Foundations.ThresholdBLSAccountGame
