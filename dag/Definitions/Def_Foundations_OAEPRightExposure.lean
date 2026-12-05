import Definitions.Def_Foundations_OAEPRetainedChallenge
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-! Conditional exposure of the retained right mask in guarded OAEP and OAEP+.
Fix the public challenge preimage blocks t,v. Until the continuation reads
the right-mask address of v, its candidate seed list is independent of that
address's raw random answer. The estimate includes private and public reads. -/
namespace Foundations.OAEPRightExposure
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPChallengeReadHit
open scoped ENNReal

def right (plus : Bool) (v : Word) := true::(if plus then false::v else v)
def install (st : ROM.State) (q raw : Word) := program (record false st q) q raw
def seed (h : ℕ) (t raw : Word) := OTP.xorWord t (raw.take h)

noncomputable def run {α : Type} (p : Params) (st : ROM.State) (P : Script α) :=
  ProbOracleComp.runWith (handler p st) P empty

theorem masked_uniform (p : Params) (h : ℕ) (t : Word) (ht : t.length=h) (cap : h≤p.outLen) :
    (uniformWord p.outLen).map (seed h t)=uniformWord h := by
  have proj : (uniformWord p.outLen).map (List.take h)=uniformWord h := BitString.uniformList_take cap
  rw [←OAEPFreshChallenge.shift h t ht,←proj,PMF.map_comp]
  rfl

theorem unread (p : Params) (st : ROM.State) (q raw : Word) {α : Type} (P : Script α)
    (z : α × ROM.State) (h : ¬hit {q} z.2) :
    run p (install st q raw) P z=run p st P z := by
  apply (agree p (install st q raw) st {q} ?_).run_apply P empty z.1 z.2 h
  intro x hx
  have neq : x≠q := hx
  simp [install,program,record,List.lookup,beq_eq_false_iff_ne.mpr neq]

theorem without_right {α : Type} (p : Params) (st : ROM.State) (q : Word) (h : ℕ)
    (t : Word) (ht : t.length=h) (cap : h≤p.outLen) (P : Script α)
    (attempts : α × ROM.State → Finset Word) (Q : ℕ)
    (budget : ∀ z∈(run p st P).support,(attempts z).card≤Q) :
    (∑' raw,uniformWord p.outLen raw *
      (run p (install st q raw) P).toOuterMeasure
        {z | seed h t raw∈attempts z ∧ ¬hit {q} z.2}) ≤ Q*(1/2^h:ℝ≥0∞) := by
  classical
  let D := run p st P
  let U := uniformWord p.outLen
  have row (raw : Word) :
      (run p (install st q raw) P).toOuterMeasure {z | seed h t raw∈attempts z ∧ ¬hit {q} z.2}
        ≤ D.toOuterMeasure {z | seed h t raw∈attempts z} := by
    simp only [PMF.toOuterMeasure_apply];apply tsum_le_tsum;intro z
    by_cases hy : seed h t raw∈attempts z
    · by_cases hh : hit {q} z.2
      · simp [Set.indicator,hy,hh]
      · simp [Set.indicator,hy,hh,D,unread p st q raw P z hh]
    · simp [Set.indicator,hy]
  let test := fun raw (z : α × ROM.State) => if seed h t raw∈attempts z then (1:ℝ≥0∞) else 0
  have coin (z : α × ROM.State) (hz : z∈D.support) :
      (∑' raw,U raw*test raw z)≤ Q*(1/2^h:ℝ≥0∞) := by
    have eq : (∑' raw,U raw*test raw z) = (uniformWord h).toOuterMeasure (attempts z : Set Word) := by
      rw [←masked_uniform p h t ht cap,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply]
      apply tsum_congr;intro raw;by_cases v : seed h t raw∈attempts z <;> simp [test,Set.indicator,v,U]
    rw [eq]
    apply (BitString.toOuterMeasure_uniformList_finset_le ..).trans
    gcongr; exact_mod_cast budget _ hz
  calc _ ≤ ∑' raw,U raw * D.toOuterMeasure {z | seed h t raw∈attempts z} :=
          tsum_le_tsum fun raw => mul_le_mul_right (row raw) _
       _ = ∑' raw,∑' z,U raw*(D z*test raw z) := by
          apply tsum_congr;intro raw;rw [PMF.toOuterMeasure_apply,←ENNReal.tsum_mul_left]
          apply tsum_congr;intro z;by_cases v : seed h t raw∈attempts z <;> simp [Set.indicator,test,v]
       _ = ∑' z,D z*(∑' raw,U raw*test raw z) := by
          rw [ENNReal.tsum_comm];apply tsum_congr;intro z;rw [←ENNReal.tsum_mul_left]
          apply tsum_congr;intro raw;ring
       _ ≤ ∑' z,D z*(Q*(1/2^h:ℝ≥0∞)) := by
          apply tsum_le_tsum;intro z
          by_cases hz : z∈D.support
          · exact mul_le_mul_right (coin z hz) _
          · simp [(PMF.apply_eq_zero_iff ..).mpr hz]
       _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem split {α : Type} (p : Params) (st : ROM.State) (plus : Bool) (v : Word) (h : ℕ)
    (t : Word) (ht : t.length=h) (cap : h≤p.outLen) (P : Script α)
    (attempts : α × ROM.State → Finset Word) (Q : ℕ)
    (budget : ∀ z∈(run p st P).support,(attempts z).card≤Q) :
    let L := fun raw => run p (install st (right plus v) raw) P
    (∑' raw,uniformWord p.outLen raw * (L raw).toOuterMeasure {z | seed h t raw∈attempts z}) ≤
      (∑' raw,uniformWord p.outLen raw * (L raw).toOuterMeasure
        {z | seed h t raw∈attempts z ∧ hit {right plus v} z.2}) + Q*(1/2^h:ℝ≥0∞) := by
  classical
  intro L
  apply le_trans _ (add_le_add_right (without_right p st (right plus v) h t ht cap P attempts Q budget) _)
  rw [←ENNReal.tsum_add]
  apply tsum_le_tsum;intro raw
  dsimp only [L];rw [←mul_add];apply mul_le_mul_right
  apply le_trans _ (MeasureTheory.measure_union_le ..)
  apply MeasureTheory.OuterMeasure.mono
  intro z hz
  by_cases hh : hit {right plus v} z.2
  · exact Or.inl ⟨hz,hh⟩
  · exact Or.inr ⟨hz,hh⟩
/-- Draw the two preimage blocks independently of the retained raw answer.
The underlying seed is recovered by a second XOR with the same mask. -/
theorem canonical {α : Type} (p : Params) (h z : ℕ) (F : Word → Word → Word → Word → PMF α) :
    (OAEPRetainedChallenge.draws p h (uniformWord z)).bind
      (fun c => F c.1 (seed h c.1 c.2.2) c.2.1 c.2.2) =
    (uniformWord z).bind fun v => (uniformWord p.outLen).bind fun raw =>
      (uniformWord h).bind fun t => F (seed h t raw) t v raw := by
  simp only [OAEPRetainedChallenge.draws,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [PMF.bind_comm (uniformWord h) (uniformWord z)]
  apply Probability.PMF.bind_congr_on_support
  intro v _
  rw [PMF.bind_comm (uniformWord h) (uniformWord p.outLen)]
  apply Probability.PMF.bind_congr_on_support
  intro raw _
  have eq : (uniformWord h).map (fun t => seed h t raw)=uniformWord h :=
    BitString.uniformList_map_of_bijective _ (OTP.xorWord_right_bijective (raw.take h))
      (fun _ => OTP.length_xorWord _ _) h
  conv_lhs => rw [←eq]
  rw [PMF.bind_map]
  simp [seed,Function.comp_def,OTP.xorWord_xorWord_right]

/-- Reorder the retained challenge coins before averaging a transcript score. -/
theorem average (p : Params) (h z : ℕ) (F : Word → Word → Word → Word → ℝ≥0∞) :
    (∑' c,OAEPRetainedChallenge.draws p h (uniformWord z) c *
      F c.1 (seed h c.1 c.2.2) c.2.1 c.2.2) =
    ∑' v,uniformWord z v * ∑' t,uniformWord h t * ∑' raw,uniformWord p.outLen raw *
      F (seed h t raw) t v raw := by
  classical
  let score := fun c : Word × Word × Word × Word => F c.1 c.2.1 c.2.2.1 c.2.2.2
  have eq := congrArg (fun μ : PMF (Word × Word × Word × Word) => ∑' c, μ c * score c)
    (canonical p h z (fun r t v raw => PMF.pure (r,t,v,raw)))
  simp only [Probability.PMF.tsum_bind_mul,PMF.pure_apply,ite_mul,one_mul,zero_mul,
    tsum_ite_eq,tsum_ite_eq',score] at eq
  rw [eq]
  apply tsum_congr; intro v
  congr 1
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr;intro t;apply tsum_congr;intro raw;ring

def blocks (plus : Bool) (h z : ℕ) (t v : Word) :=
  if plus then v++t else OAEPData.word h z (t,v)

/-- The full retained experiment charges a seed-address read either to a
joint read of the right-mask address or to a bounded hidden-seed guess. -/
theorem challenge {α : Type} (plus : Bool) (p : Params) (h z Q : ℕ) (cap : h≤p.outLen)
    (st : ROM.State) (next : Word → Script α) (targets : Word → Set Word)
    (attempts : Word → Word → α × ROM.State → Finset Word)
    (cover : ∀ r t v y,hit (targets r) y.2 → r∈attempts t v y)
    (budget : ∀ t v y,y∈(run p st (next (blocks plus h z t v))).support → (attempts t v y).card≤Q) :
    OAEPRetainedChallenge.risk plus p h z st next targets ≤
      (∑' v,uniformWord z v * ∑' t,uniformWord h t * ∑' raw,uniformWord p.outLen raw *
        (run p (install st (right plus v) raw) (next (blocks plus h z t v))).toOuterMeasure
          {y | seed h t raw∈attempts t v y ∧ hit {right plus v} y.2}) + Q*(1/2^h:ℝ≥0∞) := by
  let F := fun r t v raw => (run p (install st (right plus v) raw)
    (next (blocks plus h z t v))).toOuterMeasure {y | hit (targets r) y.2}
  change (∑' c,OAEPRetainedChallenge.draws p h (uniformWord z) c *
    F c.1 (seed h c.1 c.2.2) c.2.1 c.2.2) ≤ _
  rw [average]
  let joint := fun v t raw => (run p (install st (right plus v) raw)
    (next (blocks plus h z t v))).toOuterMeasure
      {y | seed h t raw∈attempts t v y ∧ hit {right plus v} y.2}
  let err : ℝ≥0∞ := Q*(1/2^h)
  have norm (n : ℕ) (f : Word → ℝ≥0∞) :
      (∑' x,uniformWord n x * f x)+err = ∑' x,uniformWord n x*(f x+err) := by
    simp [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe]
  rw [norm z]
  apply tsum_le_tsum;intro v;apply mul_le_mul_right
  rw [norm h]
  apply tsum_le_tsum;intro t
  by_cases ht : t∈(uniformWord h).support
  · apply mul_le_mul_right
    apply le_trans _ (split p st plus v h t (BitString.length_of_mem_support_uniformList ht)
      cap _ (attempts t v) Q (budget t v))
    apply tsum_le_tsum;intro raw;apply mul_le_mul_right
    exact MeasureTheory.OuterMeasure.mono _ (fun y hy => cover _ _ _ y hy)
  · simp [(PMF.apply_eq_zero_iff ..).mpr ht]
end Foundations.OAEPRightExposure
