import Definitions.Def_Foundations_ThresholdBLSSelectedInstall
import Definitions.Def_Foundations_ThresholdBLSSelectedHost
import Definitions.Def_Foundations_ThresholdBLSGroupedSource
import Definitions.Def_Foundations_ThresholdBLSScaledChoice

/-! Compare a physically installed grouped transcript with the honest source trial at each
ordinary key and hash table, before averaging over the original selector. -/
namespace Foundations.ThresholdBLSGroupedTrial
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity ThresholdBLSOracle
open ThresholdBLSSelection ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic
open Probability.PMF
variable (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (A : Adversary)
def limits := Limits.mk i.owners i.cols
noncomputable def play (c : Choice) (k : BLSGroupROM.Scalar i.P) (H : M → BLSGroupROM.Scalar i.P) (Q : ℕ) (r : Fin c.d → F i.P) :=
  let sh := fun j => i.mat c.n c.d j (field i.P k,r)
  (A.attack.runWith (real i.P code (grouped (i.counts c.n c.d)) sh (field i.P ∘ H) Q)
    (ThresholdBLSGroupedSource.view i.P i.counts c (i.P.val.g2 k.val) (fun j => i.P.val.g2 (sh j).val) (fun j => sh j)) []).map
    (fun z => BLSForgery.finish i.P code k H z.1 z.2)
open Classical in
noncomputable def trial (raw : W) (k : BLSGroupROM.Scalar i.P) (H : M → BLSGroupROM.Scalar i.P) (Q : ℕ) :=
  (parse (limits i) raw).elim (PMF.pure none) fun c =>
    if i.rows<∑ j,i.counts c.n c.d j ∨ ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSGroupedSource.rows i.counts c)
    then PMF.pure none else (uniformOfFintype (Fin c.d → F i.P)).bind (play i code A c k H Q)
theorem honest (x : W) (Q : ℕ) :
    ThresholdBLSGroupedSource.experiment i.P code i.counts i.mat A (limits i) i.rows x Q=
      (BLSGroupROM.uniformScalar i.P).bind (fun k => (pi (fun _ : M => BLSGroupROM.uniformScalar i.P)).bind
        (fun H => (A.select.run x).bind fun raw => trial i code A raw k H Q)) := by
  classical
  rw [ThresholdBLSGroupedSource.experiment,start,PMF.bind_map]
  symm;rw [ThresholdBLSFixedGame.commute]
  apply congrArg (PMF.bind _);funext raw
  cases hc : parse (limits i) raw with
  | none => simp [trial,hc]
  | some c =>
    by_cases bad : i.rows<∑ j,i.counts c.n c.d j ∨ ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSGroupedSource.rows i.counts c)
    · simp [trial,hc,bad]
    · simp only [trial,hc,Option.elim_some,ite_eq_right_iff,if_neg bad,Function.comp_apply]
      apply congrArg (PMF.bind _);funext k
      apply congrArg (PMF.bind _);funext H
      rw [PMF.map_bind];rfl

theorem public_eq (c : Choice) (hd : c.d ≤ i.cols) (u r : Fin i.cols → F i.P) (k : BLSGroupROM.Scalar i.P)
    (hidden : ∀ j : Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,localVector hd u)=0) :
    let a := field i.P k
    let sh := fun j => i.mat c.n c.d j (a,localVector hd r+a • localVector hd u)
    ThresholdBLSSelectedView.view i c hd u r a=
      ThresholdBLSGroupedSource.view i.P i.counts c (i.P.val.g2 k.val) (fun j => i.P.val.g2 (sh j).val) (fun j => sh j) := by
  intro a sh
  have key : a.val=k.val := ZMod.val_natCast_of_lt k.isLt
  unfold ThresholdBLSSelectedView.view ThresholdBLSGroupedSource.view
  rw [key]
  apply congrArg (fun sec => encodeTuple [c.state,i.P.val.g2 k.val,ThresholdBLSSelectedView.publicView i c hd u r a,sec])
  unfold ThresholdBLSSelectedView.secrets
  apply congrArg (grouped _)
  funext j
  by_cases h : j.1∈c.coalition
  · have mem : j∈ThresholdBLSGroupedSource.rows i.counts c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simp only [h,mem,ite_true,dif_pos]
    rw [show sh j=i.mat c.n c.d j (0,localVector hd r) from ThresholdBLSEmbedding.corrupt i.P
      (i.mat c.n c.d) (localVector hd u) (localVector hd r) j a (hidden j h)]
    rfl
  · have mem : j∉ThresholdBLSGroupedSource.rows i.counts c := fun m => h (Finset.mem_filter.mp m).2
    simp [h,mem]

noncomputable def process (I : Machine) (k : BLSGroupROM.Scalar i.P) (H : M → BLSGroupROM.Scalar i.P) (Q : ℕ) (state : W) :=
  (ThresholdBLSSelectedHost.process i code I A.attack (field i.P k) (field i.P ∘ H) Q state).map
    (fun z => BLSForgery.finish i.P code k H z.1 z.2)
theorem played (c : Choice) (hn : c.n ≤ i.owners) (hd : c.d ≤ i.cols) (hr : (ns i c).sum ≤ i.rows)
    (u r : Fin i.cols → F i.P) (k : BLSGroupROM.Scalar i.P) (H : M → BLSGroupROM.Scalar i.P) (Q : ℕ)
    (hidden : ∀ j : Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,localVector hd u)=0) (I : Machine)
    (fit : (ThresholdBLSSelectedView.groupedRecord i c hd u r (field i.P k)).length≤I.time) :
    process i code A I k H Q (ThresholdBLSSelectedView.groupedRecord i c hd u r (field i.P k))=
      play i code A c k H Q (localVector hd r+field i.P k • localVector hd u) := by
  unfold process
  rw [ThresholdBLSSelectedView.groupedRecord,ThresholdBLSSelectedHost.transcript _ _ _ _ _ _ _ _ _ _ _ _ hn
    (by simpa only [ThresholdBLSGroupReply.length_order,ns] using hr) fit,public_eq i c hd u r k hidden];rfl
end Foundations.ThresholdBLSGroupedTrial
