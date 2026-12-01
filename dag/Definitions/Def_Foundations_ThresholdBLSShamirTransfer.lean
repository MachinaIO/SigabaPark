import Definitions.Def_Foundations_ThresholdBLSFlatInstall

/-! Average the flat Shamir transcripts over the original selector and both ordinary BLS
random choices. Every infeasible roster, threshold or coalition contributes zero source success. -/
namespace Foundations.ThresholdBLSShamirTransfer
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSShamirShape Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (A : Adversary) (cap : Limits) (x : W) (t Q : ℕ)
noncomputable def installer := ThresholdBLSFlatInstall.machine P cap A x t
noncomputable def selected := ThresholdBLSFlatInstall.selected P cap A x t
noncomputable def reducer := ThresholdBLSFlatRosterHost.machine (shape P cap) (installer P A cap x t) A.attack
noncomputable def actual (raw : W) (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) :=
  ((selected P A cap x t).run (encodeTuple [raw,P.val.g2 k.val])).bind
    (ThresholdBLSShamirTrial.process P code A cap (installer P A cap x t) k H Q)
theorem dst : BLSForgery.experiment P code Q (reducer P A cap x t)=
    (BLSGroupROM.uniformScalar P).bind (fun k => (pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind
      (fun H => (A.select.run x).bind (fun raw => actual P code A cap x t Q raw k H))) := by
  unfold BLSForgery.experiment
  apply congrArg (PMF.bind _);funext k
  apply congrArg (PMF.bind _);funext H
  let f := fun z : W × List M => BLSForgery.finish P code k H z.1 z.2
  change PMF.bind _ (PMF.pure ∘ f)=_
  rw [PMF.bind_pure_comp]
  let a := field P k
  have law := ThresholdBLSFlatRosterHost.launch (shape P cap) code (installer P A cap x t) A.attack a (field P ∘ H) Q
  have hk : ThresholdBLSLinear.scalar P a=k := scalar_field P k
  have key : a.val=k.val := ZMod.val_natCast_of_lt k.isLt
  have hh : ThresholdBLSLinear.scalar P ∘ (field P ∘ H)=H := funext (fun m => scalar_field P (H m))
  rw [hk,key,hh] at law
  rw [show (reducer P A cap x t).runWith _ _ []=_ from law,PMF.map_bind]
  have init := ThresholdBLSFlatInstall.introduced P cap A x t a
  rw [key] at init
  rw [show (installer P A cap x t).run _=_ from init,PMF.bind_bind];rfl

theorem branchWith (I E : Machine) (raw : W) (support : raw∈(A.select.run x).support)
    (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P)
    (initLaw : I.run (P.val.g2 k.val)=(A.select.run x).bind (fun w => E.run (encodeTuple [w,P.val.g2 k.val])))
    (valid : ∀ c : Choice,c.word=raw → c.n≤cap.roster → ∀ hd : c.d≤cap.dimension,c.bits.length=c.n →
      c.d<c.n ∧ c.n<P.val.q ∧ c.coalition.card≤c.d →
      ∃ u : Fin cap.dimension → F P,E.run (encodeTuple [raw,P.val.g2 k.val])=
        (ThresholdBLSCoins.vector P t).map (fun r => ThresholdBLSShamirTrial.flatRecord P cap c hd u r k)) :
    ThresholdBLSCoins.survival t ^ cap.dimension * prob (ThresholdBLSShamirTrial.trial P code A cap raw k H Q) (BLSMarking.eligible Q) ≤
      prob ((E.run (encodeTuple [raw,P.val.g2 k.val])).bind (ThresholdBLSShamirTrial.process P code A cap I k H Q)) (BLSMarking.eligible Q) := by
  classical
  have abort : prob (PMF.pure (none:BLSMarking.Transcript M)) (BLSMarking.eligible Q)=0 := by
    unfold prob;rw [PMF.toOuterMeasure_pure_apply];simp [BLSMarking.eligible]
  unfold ThresholdBLSShamirTrial.trial
  cases hc : parse cap raw with
  | none => rw [Option.elim_none,abort,mul_zero];exact ENNReal.toReal_nonneg
  | some c =>
    simp only [Option.elim_some]
    split
    next good =>
      obtain ⟨eq,hn,hd,hb⟩ := ThresholdBLSAccountChoices.parsed _ _ _ hc
      obtain ⟨u,law⟩ := valid c eq hn hd hb good
      let S := fun r => ThresholdBLSShamirTrial.flatRecord P cap c hd u r k
      have fits (r : Fin cap.dimension → F P) (hs : r∈(ThresholdBLSCoins.vector P t).support) : (S r).length ≤ I.time := by
        apply MLoop.length_le_time_of_mem_run I (P.val.g2 k.val)
        rw [initLaw]
        apply (PMF.mem_support_bind_iff ..).mpr
        refine ⟨raw,support,?_⟩;rw [law];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hs,rfl⟩
      let f := fun r : Fin cap.dimension → F P => ThresholdBLSShamirTrial.play P code A c k H Q
        (ThresholdBLSRectangularKernel.restrict hd r+field P k • ThresholdBLSRectangularKernel.restrict hd u)
      have uniform : (uniformOfFintype (Fin cap.dimension → F P)).bind f=
          (uniformOfFintype (Fin c.d → F P)).bind (ThresholdBLSShamirTrial.play P code A c k H Q) :=
        (ThresholdBLSRosterMarginal.restrict hd (fun r => ThresholdBLSShamirTrial.play P code A c k H Q
          (r+field P k • ThresholdBLSRectangularKernel.restrict hd u))).trans (ThresholdBLSEmbedding.joint P _ _ _)
      rw [law,PMF.bind_map,←uniform]
      have lhs : (ThresholdBLSCoins.vector P t).bind (ThresholdBLSShamirTrial.process P code A cap I k H Q ∘ S)=
          (ThresholdBLSCoins.vector P t).bind f := by
        apply Probability.PMF.bind_congr_on_support
        intro r hs;exact ThresholdBLSShamirTrial.played P code A cap c hn hd u r k H Q I (fits r hs)
      rw [show (ThresholdBLSCoins.vector P t).bind _=_ from lhs]
      simpa only [Fintype.card_fin] using ThresholdBLSCoins.event P t f (BLSMarking.eligible Q)
    next => rw [abort,mul_zero];exact ENNReal.toReal_nonneg

theorem game : ThresholdBLSCoins.survival t ^ cap.dimension * prob (ThresholdBLSShamirSource.experiment P code A cap x Q)
    (BLSMarking.eligible Q) ≤ prob (BLSForgery.experiment P code Q (reducer P A cap x t)) (BLSMarking.eligible Q) := by
  rw [ThresholdBLSShamirTrial.honest,dst]
  have hs := pow_nonneg (ThresholdBLSScaledChoice.survival t) cap.dimension
  apply ThresholdBLSScaledChoice.bind _ hs;intro k _
  apply ThresholdBLSScaledChoice.bind _ hs;intro H _
  apply ThresholdBLSScaledChoice.bind _ hs;intro raw supp
  apply branchWith P code A cap x t Q (installer P A cap x t) (selected P A cap x t) raw supp k H
  · have h := ThresholdBLSFlatInstall.introduced P cap A x t (field P k)
    rw [show (field P k).val=k.val from ZMod.val_natCast_of_lt k.isLt] at h
    exact h
  · intro c eq hn hd hb good
    subst raw
    exact ThresholdBLSFlatInstall.valid P cap A x t c hn hd hb good supp k
end Foundations.ThresholdBLSShamirTransfer
