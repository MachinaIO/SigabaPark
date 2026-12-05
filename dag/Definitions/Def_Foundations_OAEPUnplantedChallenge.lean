import Definitions.Def_Foundations_OAEPDeferredMask

/-! A challenge with independent preimage blocks and an ordinary public
relay. The hit score reads the right answer from the simulator's final
cache. Only an address already cached before the challenge costs an
additional right-block collision probability. -/
namespace Foundations.OAEPUnplantedChallenge
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPJournalInterpreter OAEPRightExposure
open scoped ENNReal

def old (plus : Bool) (s : ROM.State) := (s.table.map (fun kv => kv.1.drop (if plus then 2 else 1))).toFinset
theorem fresh (plus : Bool) (s : ROM.State) (v : Word) (good : v∉old plus s) :
    s.table.lookup (right plus v)=none := by
  apply List.lookup_eq_none_iff.mpr
  intro kv mem
  simp only [bne_iff_ne]
  intro eq
  apply good
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨kv,mem,by rw [←eq];cases plus <;> rfl⟩
theorem collision (plus : Bool) (s : ROM.State) (z : ℕ) :
    (uniformWord z).toOuterMeasure (old plus s : Set Word) ≤ s.table.length*(1/2^z:ℝ≥0∞) := by
  apply (BitString.toOuterMeasure_uniformList_finset_le ..).trans
  have le : (old plus s).card≤s.table.length := (List.toFinset_card_le _).trans_eq (List.length_map ..)
  gcongr

noncomputable def run {α : Type} (p : Params) (s : ROM.State) (P : Script α) :=
  (OAEPRelayExposure.replay p s P).map Prod.fst

theorem output {α : Type} (p : Params) (s : ROM.State) (P : Script α) :
    (lazyRun p P s).map Prod.fst=run p s P := by
  apply (OAEPChallengeReadHit.output p s P).trans
  have law := congrArg (PMF.map Prod.fst) (OAEPRelayExposure.journal p s P)
  simpa [run,OAEPRightExposure.run,PMF.map_comp,Function.comp_def,Prod.fst] using law

theorem deferred {α : Type} (p : Params) (s : ROM.State) (q : Word) (len : q.length≤p.maxInput)
    (missing : s.table.lookup q=none) (P : Script α) :
    ((uniformWord p.outLen).bind fun raw => run p (OAEPRightExposure.install s q raw) P)=run p s P := by
  have law := congrArg (PMF.map (fun z : Word × α × List Word => z.2.1))
    (OAEPDeferredMask.replay p s q len missing P)
  simpa [run,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.map,PMF.bind_bind,PMF.bind_const] using law.symm

noncomputable def ideal {α : Type} (plus : Bool) (p : Params) (h z : ℕ) (s : ROM.State) (next : Word → Script α) :=
  (uniformWord z).bind fun v => (uniformWord h).bind fun t => run p s (next (blocks plus h z t v))

theorem remove {α : Type} (plus : Bool) (p : Params) (h z : ℕ) (s : ROM.State) (next : Word → Script α)
    (fit : ∀ v : Word,v.length=z → (right plus v).length≤p.maxInput) :
    CloseTo (OAEPRetainedChallenge.ideal plus p h z s next) (ideal plus p h z s next)
      (s.table.length*(1/2^z:ℝ≥0∞)) := by
  let F := fun (_ t v raw : Word) => run p (OAEPRightExposure.install s (right plus v) raw) (next (blocks plus h z t v))
  have original : OAEPRetainedChallenge.ideal plus p h z s next =
      (OAEPRetainedChallenge.draws p h (uniformWord z)).bind (fun c => F c.1 (seed h c.1 c.2.2) c.2.1 c.2.2) := by
    unfold OAEPRetainedChallenge.ideal
    apply Probability.PMF.bind_congr_on_support;intro c _;apply output
  rw [original,canonical]
  apply (CloseTo.bind_of_eq_on (uniformWord z) _ _ (old plus s : Set Word) ?_).mono
  · exact collision .. 
  · intro v hv missing
    rw [PMF.bind_comm]
    apply Probability.PMF.bind_congr_on_support;intro t _
    exact deferred p s _ (fit v (BitString.length_of_mem_support_uniformList hv)) (fresh plus s v missing) _

def seen (plus : Bool) (h : ℕ) (m t v : Word) (s past : ROM.State) :=
  let q := right plus v
  OAEPRelayExposure.exposed plus m (seed h t (((s.table++past.table).lookup q).getD [])) v s.publicLog.toFinset

noncomputable def score {α : Type} (plus : Bool) (p : Params) (h z : ℕ) (s : ROM.State) (next : Word → Script α)
    (m : Word) := ∑' v,uniformWord z v * ∑' t,uniformWord h t *
      (OAEPRelayExposure.replay p s (next (blocks plus h z t v))).toOuterMeasure {y | seen plus h m t v y.2 s}

theorem score_bound {α : Type} (plus : Bool) (p : Params) (h z : ℕ) (s : ROM.State) (next : Word → Script α)
    (m : Word) (fit : ∀ v : Word,v.length=z → (right plus v).length≤p.maxInput) :
    OAEPRelayExposure.publicJoint plus p h z m s next ≤ score plus p h z s next m +
      s.table.length*(1/2^z:ℝ≥0∞) := by
  classical
  apply le_trans _ (add_le_add_right (collision plus s z) _)
  unfold OAEPRelayExposure.publicJoint score
  rw [PMF.toOuterMeasure_apply,←ENNReal.tsum_add]
  apply tsum_le_tsum;intro v
  by_cases bad : v∈old plus s
  · simp only [Set.indicator_of_mem (show v∈(old plus s : Set Word) from bad)]
    apply le_trans _ (le_add_left le_rfl)
    conv_rhs => rw [←mul_one ((uniformWord z) v)]
    apply mul_le_mul_right
    calc _ ≤ ∑' t,uniformWord h t*1 := by
          apply tsum_le_tsum;intro t;apply mul_le_mul_right
          calc _ ≤ ∑' raw,uniformWord p.outLen raw*1 := by
                 apply tsum_le_tsum;intro raw;apply mul_le_mul_right;exact (MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
               _ = 1 := by simp [PMF.tsum_coe]
         _ = 1 := by simp [PMF.tsum_coe]
  · simp only [Set.indicator_of_notMem (show v∉(old plus s : Set Word) from bad),add_zero]
    by_cases hv : v∈(uniformWord z).support
    · apply mul_le_mul_right;apply tsum_le_tsum;intro t;apply mul_le_mul_right
      have transfer := OAEPDeferredMask.hit p s (right plus v) (fit v (BitString.length_of_mem_support_uniformList hv))
        (fresh plus s v bad) (next (blocks plus h z t v))
        (fun raw _ log => seed h t raw∈log.toFinset.image (OAEPJournalExposure.parse plus m))
      simpa [seen,OAEPRelayExposure.exposed,and_comm] using transfer.le
    · simp [(PMF.apply_eq_zero_iff ..).mpr hv]
end Foundations.OAEPUnplantedChallenge
