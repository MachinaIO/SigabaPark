import Definitions.Def_Foundations_ThresholdBLSGroupedTrial

/-! End-to-end game loss for the compiled grouped reduction, integrating over every raw
first-stage output, the ordinary BLS key and the shared random oracle. -/
namespace Foundations.ThresholdBLSGroupedTransfer
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSSelection ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic
open Probability.PMF
variable (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (A : Adversary) (x : W) (t Q : ℕ)
noncomputable def installer := ThresholdBLSSelectedInstall.machine i A x t
noncomputable def reducer := ThresholdBLSSelectedHost.machine i (installer i A x t) A.attack
noncomputable def selected := (ThresholdBLSSelectedInstall.selected i t (ThresholdBLSSelectedInstall.selector i A x).bound).M
noncomputable def actual (raw : W) (k : BLSGroupROM.Scalar i.P) (H : M → BLSGroupROM.Scalar i.P) :=
  ((selected i A x t).run (encodeTuple [raw,i.P.val.g2 k.val])).bind
    (ThresholdBLSGroupedTrial.process i code A (installer i A x t) k H Q)
theorem dst : BLSForgery.experiment i.P code Q (reducer i A x t)=
    (BLSGroupROM.uniformScalar i.P).bind (fun k => (pi (fun _ : M => BLSGroupROM.uniformScalar i.P)).bind
      (fun H => (A.select.run x).bind (fun raw => actual i code A x t Q raw k H))) := by
  unfold BLSForgery.experiment
  apply congrArg (PMF.bind _);funext k
  apply congrArg (PMF.bind _);funext H
  let f := fun z : W × List M => BLSForgery.finish i.P code k H z.1 z.2
  change PMF.bind _ (PMF.pure ∘ f)=_
  rw [PMF.bind_pure_comp]
  let a := field i.P k
  have law := ThresholdBLSSelectedHost.launch i code (installer i A x t) A.attack a (field i.P ∘ H) Q
  have hk : scalar i.P a=k := scalar_field i.P k
  have key : a.val=k.val := ZMod.val_natCast_of_lt k.isLt
  have hh : ThresholdBLSLinear.scalar i.P ∘ (field i.P ∘ H)=H := funext (fun m => scalar_field i.P (H m))
  rw [hk,key,hh] at law
  rw [show (reducer i A x t).runWith _ _ []=_ from law,PMF.map_bind]
  have init := ThresholdBLSSelectedInstall.law i A x t a
  rw [key] at init
  rw [show (installer i A x t).run _=_ from init,PMF.bind_bind];rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1300000 in
theorem branchWith (I E D : Machine) (bound : ℕ) (raw : W) (support : raw∈(A.select.run x).support) (k : BLSGroupROM.Scalar i.P) (H : M → BLSGroupROM.Scalar i.P)
    (drawLaw : D.run (i.P.val.g2 (field i.P k).val)=(A.select.run x).map (fun raw => encodeTuple [raw,i.P.val.g2 (field i.P k).val]))
    (clock : D.time≤bound)
    (initLaw : I.run (i.P.val.g2 (field i.P k).val)=(A.select.run x).bind fun raw => E.run (encodeTuple [raw,i.P.val.g2 k.val]))
    (valid : ∀ c : Choice,∀ hn : c.n ≤ i.owners,∀ hd : c.d ≤ i.cols,(ns i c).sum ≤ i.rows → c.bits.length=c.n →
      (encodeTuple [c.word,i.P.val.g2 (field i.P k).val]).length≤bound →
      ¬ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition) →
      ∃ u : Fin i.cols → F i.P,E.run (encodeTuple [c.word,i.P.val.g2 (field i.P k).val])=
        (ThresholdBLSCoins.vector i.P t).map (fun r => ThresholdBLSSelectedView.groupedRecord i c hd u r (field i.P k)) ∧
        ∀ j : Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,localVector hd u)=0) :
    ThresholdBLSCoins.survival t ^ i.cols * prob (ThresholdBLSGroupedTrial.trial i code A raw k H Q) (BLSMarking.eligible Q) ≤
      prob ((E.run (encodeTuple [raw,i.P.val.g2 k.val])).bind (ThresholdBLSGroupedTrial.process i code A I k H Q)) (BLSMarking.eligible Q) := by
  classical
  let a := field i.P k
  have key : a.val=k.val := ZMod.val_natCast_of_lt k.isLt
  have abort : prob (PMF.pure (none:BLSMarking.Transcript M)) (BLSMarking.eligible Q)=0 := by
    unfold prob;rw [PMF.toOuterMeasure_pure_apply];simp [BLSMarking.eligible]
  unfold ThresholdBLSGroupedTrial.trial
  cases hc : parse (ThresholdBLSGroupedTrial.limits i) raw with
  | none => rw [Option.elim_none,abort,mul_zero];exact ENNReal.toReal_nonneg
  | some c =>
    simp only [Option.elim_some]
    split
    next => rw [abort,mul_zero];exact ENNReal.toReal_nonneg
    next good =>
      obtain ⟨eq,hn,hd,hb⟩ := ThresholdBLSAccountChoices.parsed _ _ _ hc
      have hr : (ns i c).sum ≤ i.rows := by
        have h := not_lt.mp (fun e => good (.inl e))
        simpa [ns,List.sum_ofFn] using h
      have fit : (encodeTuple [c.word,i.P.val.g2 a.val]).length ≤ bound := (MLoop.length_le_time_of_mem_run D _ _ (by
        rw [drawLaw,eq];exact (PMF.mem_support_map_iff ..).mpr ⟨raw,support,rfl⟩)).trans clock
      obtain ⟨u,law,hidden⟩ := valid c hn hd hr hb fit (fun e => good (.inr e))
      rw [eq,key] at law
      let S := fun r => ThresholdBLSSelectedView.groupedRecord i c hd u r a
      have recordFit (r : Fin i.cols → F i.P) (hs : r∈(ThresholdBLSCoins.vector i.P t).support) :
          (S r).length ≤ I.time := by
        apply MLoop.length_le_time_of_mem_run _ (i.P.val.g2 a.val)
        rw [initLaw]
        apply (PMF.mem_support_bind_iff ..).mpr
        refine ⟨raw,support,?_⟩
        rw [law];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hs,rfl⟩
      let f := fun r : Fin i.cols → F i.P => ThresholdBLSGroupedTrial.play i code A c k H Q
        (localVector hd r+a • localVector hd u)
      have uniform : (uniformOfFintype (Fin i.cols → F i.P)).bind f=
          (uniformOfFintype (Fin c.d → F i.P)).bind (ThresholdBLSGroupedTrial.play i code A c k H Q) :=
        (ThresholdBLSRosterMarginal.restrict hd (fun r => ThresholdBLSGroupedTrial.play i code A c k H Q
          (r+a • localVector hd u))).trans (ThresholdBLSEmbedding.joint i.P a (localVector hd u) _)
      have dest : ((E.run (encodeTuple [raw,i.P.val.g2 k.val])).bind (ThresholdBLSGroupedTrial.process i code A I k H Q))=(ThresholdBLSCoins.vector i.P t).bind f := by
        rw [law,PMF.bind_map]
        apply Probability.PMF.bind_congr_on_support
        intro r hs
        exact ThresholdBLSGroupedTrial.played i code A c hn hd hr u r k H Q hidden _ (recordFit r hs)
      rw [dest,←uniform]
      simpa only [Fintype.card_fin] using ThresholdBLSCoins.event i.P t f (BLSMarking.eligible Q)

theorem initializedAt (k : BLSGroupROM.Scalar i.P) :
    (installer i A x t).run (i.P.val.g2 (field i.P k).val)=(A.select.run x).bind fun raw =>
      (selected i A x t).run (encodeTuple [raw,i.P.val.g2 k.val]) := by
  have h := ThresholdBLSSelectedInstall.law i A x t (field i.P k)
  have key : (field i.P k).val=k.val := ZMod.val_natCast_of_lt k.isLt
  rw [key] at h ⊢;exact h
theorem selectedAt (k : BLSGroupROM.Scalar i.P) (c : Choice) (hn : c.n ≤ i.owners) (hd : c.d ≤ i.cols)
    (hr : (ns i c).sum ≤ i.rows) (hb : c.bits.length=c.n)
    (fit : (encodeTuple [c.word,i.P.val.g2 (field i.P k).val]).length≤(ThresholdBLSSelectedInstall.selector i A x).bound)
    (deny : ¬ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition)) :
    ∃ u : Fin i.cols → F i.P,(selected i A x t).run (encodeTuple [c.word,i.P.val.g2 (field i.P k).val])=
      (ThresholdBLSCoins.vector i.P t).map (fun r => ThresholdBLSSelectedView.groupedRecord i c hd u r (field i.P k)) ∧
      ∀ j : Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,localVector hd u)=0 :=
  ThresholdBLSSelectedInstall.run i c (field i.P k) t _ hn hd hr hb fit deny
theorem selectAt (k : BLSGroupROM.Scalar i.P) :
    (ThresholdBLSSelectedInstall.selector i A x).M.run (i.P.val.g2 (field i.P k).val)=
      (A.select.run x).map (fun raw => encodeTuple [raw,i.P.val.g2 (field i.P k).val]) :=
  ThresholdBLSSelectTape.run A.select x _ _ (ThresholdBLSTwistPorts.point_len ..)
theorem stageClock (D : ShamirRoot.Stage) : D.M.time≤D.bound := D.M.time_le_cost.trans D.cost

theorem branch (raw : W) (support : raw∈(A.select.run x).support) (k : BLSGroupROM.Scalar i.P) (H : M → BLSGroupROM.Scalar i.P) :
    ThresholdBLSCoins.survival t ^ i.cols * prob (ThresholdBLSGroupedTrial.trial i code A raw k H Q) (BLSMarking.eligible Q) ≤
      prob (actual i code A x t Q raw k H) (BLSMarking.eligible Q) :=
  branchWith i code A x t Q (installer i A x t) (selected i A x t) (ThresholdBLSSelectedInstall.selector i A x).M
    (ThresholdBLSSelectedInstall.selector i A x).bound raw support k H (selectAt i A x k)
    (stageClock (ThresholdBLSSelectedInstall.selector i A x)) (initializedAt i A x t k) (selectedAt i A x t k)

theorem game : ThresholdBLSCoins.survival t ^ i.cols *
    prob (ThresholdBLSGroupedSource.experiment i.P code i.counts i.mat A (ThresholdBLSGroupedTrial.limits i) i.rows x Q) (BLSMarking.eligible Q) ≤
    prob (BLSForgery.experiment i.P code Q (reducer i A x t)) (BLSMarking.eligible Q) := by
  rw [ThresholdBLSGroupedTrial.honest,dst]
  have hs := pow_nonneg (ThresholdBLSScaledChoice.survival t) i.cols
  apply ThresholdBLSScaledChoice.bind _ hs;intro k _
  apply ThresholdBLSScaledChoice.bind _ hs;intro H _
  apply ThresholdBLSScaledChoice.bind _ hs;intro raw supp
  exact branch i code A x t Q raw supp k H
end Foundations.ThresholdBLSGroupedTransfer
