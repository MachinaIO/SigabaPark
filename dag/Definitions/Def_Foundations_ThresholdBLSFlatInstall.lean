import Definitions.Def_Foundations_ThresholdBLSShamirTrial

/-! At the original selector output, complete the Shamir installation by converting
the grouped public view to the flat interface before the adversary starts. -/
namespace Foundations.ThresholdBLSFlatInstall
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSShamirShape ThresholdBLSSelectedArithmetic
variable (P : Certified.Params) (cap : Limits) (A : Adversary) (x : W) (t : ℕ)
noncomputable def groupedI := ThresholdBLSSelectedInstall.machine (shape P cap) A x t
noncomputable def groupE := (ThresholdBLSSelectedInstall.selected (shape P cap) t
  (ThresholdBLSSelectedInstall.selector (shape P cap) A x).bound).M
noncomputable def normalizer := (ThresholdBLSFlatView.machine (groupedI P cap A x t).time).M
noncomputable def machine := (groupedI P cap A x t).andThenLin (normalizer P cap A x t)
noncomputable def selected := (groupE P cap A x t).andThenLin (normalizer P cap A x t)
theorem afterBind (I E F : Machine) (μ : PMF W) (pk : W)
    (law : I.run pk=μ.bind (fun raw => E.run (encodeTuple [raw,pk]))) :
    (I.andThenLin F).run pk=μ.bind (fun raw => (E.andThenLin F).run (encodeTuple [raw,pk])) := by
  simp only [Machine.run_andThenLin,law,PMF.bind_bind]
theorem introduced (a : F P) : (machine P cap A x t).run (P.val.g2 a.val)=(A.select.run x).bind
    (fun raw => (selected P cap A x t).run (encodeTuple [raw,P.val.g2 a.val])) :=
  afterBind _ _ _ _ _ (ThresholdBLSSelectedInstall.law (shape P cap) A x t a)

theorem normalizeWith {X : Type} (G E F : Machine) (raw pk : W) (μ : PMF W) (hs : raw∈μ.support)
    (ρ : PMF X) (enc out : X → W) (hG : G.run pk=μ.bind (fun w => E.run (encodeTuple [w,pk])))
    (hE : E.run (encodeTuple [raw,pk])=ρ.map enc) (hF : ∀ r,(enc r).length≤G.time → F.run (enc r)=PMF.pure (out r)) :
    (E.andThenLin F).run (encodeTuple [raw,pk])=ρ.map out := by
  rw [Machine.run_andThenLin,hE,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr;apply hF
  apply MLoop.length_le_time_of_mem_run G pk
  rw [hG]
  apply (PMF.mem_support_bind_iff ..).mpr
  refine ⟨raw,hs,?_⟩;rw [hE];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩

noncomputable def draw := ThresholdBLSSelectedInstall.selector (shape P cap) A x
theorem drawFits (c : Choice) (k : BLSGroupROM.Scalar P) (hs : c.word∈(A.select.run x).support) :
    (encodeTuple [c.word,P.val.g2 (field P k).val]).length≤(draw P cap A x).bound := by
  let pk := P.val.g2 (field P k).val
  have law : (draw P cap A x).M.run pk=(A.select.run x).map (fun raw => encodeTuple [raw,pk]) :=
    ThresholdBLSSelectTape.run A.select x _ _ (ThresholdBLSTwistPorts.point_len ..)
  exact Cascade.PacketChain.fits (draw P cap A x) pk _ (law ▸ (PMF.mem_support_map_iff ..).mpr ⟨c.word,hs,rfl⟩)

theorem solved (c : Choice) (hn : c.n≤cap.roster) (hd : c.d≤cap.dimension) (hb : c.bits.length=c.n)
    (good : c.d<c.n ∧ c.n<P.val.q ∧ c.coalition.card≤c.d) (hs : c.word∈(A.select.run x).support)
    (k : BLSGroupROM.Scalar P) : ∃ u : Fin cap.dimension → F P,
    (groupE P cap A x t).run (encodeTuple [c.word,P.val.g2 (field P k).val])=(ThresholdBLSCoins.vector P t).map
      (fun r => ThresholdBLSSelectedView.groupedRecord (shape P cap) c hd u r (field P k)) ∧
    ∀ j : ThresholdBLSSelection.Row (one c.n c.d),j.1∈c.coalition →
      matrix P c.n c.d j (1,ThresholdBLSRectangularKernel.restrict hd u)=0 :=
  ThresholdBLSSelectedInstall.run (shape P cap) c (field P k) t (draw P cap A x).bound hn hd
    ((count P cap c).trans_le hn) hb (drawFits P cap A x c k hs) (denied P c good.1 good.2.1 good.2.2)

theorem convertRun (c : Choice) (hd : c.d≤cap.dimension) (u : Fin cap.dimension → F P) (k : BLSGroupROM.Scalar P)
    (hs : c.word∈(A.select.run x).support)
    (run : (groupE P cap A x t).run (encodeTuple [c.word,P.val.g2 (field P k).val])=(ThresholdBLSCoins.vector P t).map
      (fun r => ThresholdBLSSelectedView.groupedRecord (shape P cap) c hd u r (field P k)))
    (hidden : ∀ j : ThresholdBLSSelection.Row (one c.n c.d),j.1∈c.coalition →
      matrix P c.n c.d j (1,ThresholdBLSRectangularKernel.restrict hd u)=0) :
    (selected P cap A x t).run (encodeTuple [c.word,P.val.g2 (field P k).val])=
      (ThresholdBLSCoins.vector P t).map (fun r => ThresholdBLSShamirTrial.flatRecord P cap c hd u r k) :=
  normalizeWith (groupedI P cap A x t) (groupE P cap A x t) (normalizer P cap A x t) c.word (P.val.g2 (field P k).val)
    (A.select.run x) hs (ThresholdBLSCoins.vector P t) (fun r => ThresholdBLSSelectedView.groupedRecord (shape P cap) c hd u r (field P k))
    (fun r => ThresholdBLSShamirTrial.flatRecord P cap c hd u r k)
    (ThresholdBLSSelectedInstall.law (shape P cap) A x t (field P k)) run
    (fun r => ThresholdBLSShamirTrial.normalize P cap c hd u r k hidden (groupedI P cap A x t).time)

theorem valid (c : Choice) (hn : c.n≤cap.roster) (hd : c.d≤cap.dimension) (hb : c.bits.length=c.n)
    (good : c.d<c.n ∧ c.n<P.val.q ∧ c.coalition.card≤c.d) (hs : c.word∈(A.select.run x).support)
    (k : BLSGroupROM.Scalar P) :
    ∃ u : Fin cap.dimension → F P,(selected P cap A x t).run (encodeTuple [c.word,P.val.g2 k.val])=
      (ThresholdBLSCoins.vector P t).map (fun r => ThresholdBLSShamirTrial.flatRecord P cap c hd u r k) := by
  obtain ⟨u,run,hidden⟩ := solved P cap A x t c hn hd hb good hs k
  refine ⟨u,?_⟩
  have law := convertRun P cap A x t c hd u k hs run hidden
  rw [show (field P k).val=k.val from ZMod.val_natCast_of_lt k.isLt] at law
  exact law
end Foundations.ThresholdBLSFlatInstall
