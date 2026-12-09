import Definitions.Def_Foundations_ThresholdBLSDynamicBranch
import Definitions.Def_Foundations_ThresholdBLSAccountGame

/-! The common accountable second stage accepts every source roster within the public cap and reads only the installed public view. -/
namespace Foundations.ThresholdBLSDynamicStage
open SigabaNeo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSAccountWin
open ThresholdBLSAccountPorts (limit inputCap)
open Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)
noncomputable def finish (C : ℕ) (I : Machine) (A : Machine 2) :=
  (ThresholdBLSDynamicTail.tail P C (ThresholdBLSAccountGame.budget P I A)).M
noncomputable def width (I E : Machine) (A : Machine 2) := limit I E (ThresholdBLSAccountMachine.driver I E A
  (ThresholdBLSTwistPorts.pointSize P)).time (g1Width P)
noncomputable def machine (C : ℕ) (I : Machine) (A : Machine 2) :=
  ThresholdBLSAccountMachine.machine I (finish P C I A) A (ThresholdBLSTwistPorts.pointSize P) (g1Width P)

noncomputable def process (I E : Machine) (A : Machine 2) (k : F P) (H : M → F P) (Q : ℕ) (st : W) :=
  let O := BLSForgery.handler P code Q (scalar P k) (scalar P ∘ H)
  (A.runWith O (ThresholdBLSViewPort.result I.time [] st) []).bind fun z =>
    (ThresholdBLSAccountPorts.terminal (width P I E A) (g1Width P) E O z.1 st z.2).map fun y =>
      BLSForgery.finish P code (scalar P k) (scalar P ∘ H) y.1 y.2.2

theorem law (C : ℕ) (I : Machine) (A : Machine 2) (k : F P) (H : M → F P) (Q : ℕ) :
    let O := BLSForgery.handler P code Q (scalar P k) (scalar P ∘ H)
    (((machine P C I A).runWith O (P.val.g2 k.val) []).map fun z => BLSForgery.finish P code (scalar P k)
      (scalar P ∘ H) z.1 z.2)=(I.run (P.val.g2 k.val)).bind (process P code I (finish P C I A) A k H Q) := by
  intro O
  let E := finish P C I A
  have h := ThresholdBLSAccountMachine.run I E A (ThresholdBLSTwistPorts.pointSize P) (g1Width P) O
    (P.val.g2 k.val) (ThresholdBLSTwistPorts.point_len ..) []
  dsimp only at h
  rw [show (machine P C I A).runWith O _ []=_ from h,show ThresholdBLSAccountMachine.capped O (g1Width P)=O from cap_host P code k H Q]
  simp only [process,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rfl

theorem attack_time (I E : Machine) (A : Machine 2) : A.time≤width P I E A := by
  have eq : (ThresholdBLSAccountMachine.driver I E A (ThresholdBLSTwistPorts.pointSize P)).time=
      InSubmit.subTime (ThresholdBLSTwistPorts.pointSize P) (0+(A.time+1+(E.time+2)+1)) := rfl
  unfold width limit;rw [eq];unfold InSubmit.subTime;omega

open Classical in
theorem good {n C : ℕ} (hn : n≤C) (I : Machine) (A : Machine 2) (a : Fin n → F P) (v : Fin n) (t : ℕ)
    (view : W) (H : M → F P) (Q : ℕ) (hs : (record P a v view).length≤I.time) :
    let O := BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H)
    prob ((A.runWith O view []).map (fun z => decide (ThresholdBLSFraming.won P v t a H
      (ThresholdBLSAccountSource.output code n z.1,z.2)))) (·=true) ≤
      prob (process P code I (finish P C I A) A (a v) H Q (record P a v view)) (BLSMarking.eligible Q) := by
  classical
  intro O
  let E := finish P C I A
  have capA := attack_time P I E A
  have hs' := hs
  let known := SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) (ThresholdBLSFraming.leak P v a)
  change (encodeTuple [[],known,view]).length≤I.time at hs'
  simp [GGM.length_encodeTuple'] at hs'
  have project := ThresholdBLSViewPort.decode I.time [] [] known view (by simp) (by omega) (by omega)
  change ThresholdBLSViewPort.result I.time [] (record P a v view)=view at project
  rw [process,project]
  exact ThresholdBLSDynamicBranch.bound P code C hn A a v t view H Q (width P I E A) (ThresholdBLSAccountGame.budget P I A)
    (by unfold inputCap;omega) (by unfold ThresholdBLSAccountGame.budget;omega)

end Foundations.ThresholdBLSDynamicStage
