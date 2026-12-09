import Definitions.Def_Foundations_ROMHashImpl
import Definitions.Def_Foundations_ROMPrefix

/-! # Relating the secret-prefix proof games to the explicit implementation
The real representation injectively renames the physical hash table. The ideal representation
splits the tagged proof table into the independent PRF cache and the publicly queried hash.
Both representations preserve the entire distribution observed by the two-channel machine. -/
namespace Foundations.ROMPrefixBridge
open SigabaNeo Cslib ROM ROMHashImpl ROMPrefix
abbrev Actual := Table × ROM.State
abbrev bounds (p : PRF.Params) : ROM.Params := ⟨p.keyLen+p.inLen,p.outLen⟩

noncomputable def actual (p : PRF.Params) (b : Bool) (k : Word) (q : Port) : StateT Actual PMF Word :=
  Fin.lastCases (liftGame (ROM.hash (bounds p) true q.2))
    (fun j => ROMPRF.challenge (bounds p) p (secretPrefix p) b k (j,q.2)) q.1

theorem actual_zero (p : PRF.Params) (b : Bool) (k x : Word) :
    actual p b k (0,x) = ROMPRF.challenge (bounds p) p (secretPrefix p) b k (0,x) := rfl
theorem actual_one (p : PRF.Params) (b : Bool) (k x : Word) :
    actual p b k (1,x) = liftGame (ROM.hash (bounds p) true x) := rfl

def encodeState (k : Word) (s : Actual) : S :=
  (s.2.table.map (fun e => (address k e.1,e.2)),s.2.publicLog)

theorem renamed (k x : Word) (m : ℕ) (table : Table) :
    (memoize (fun _ => uniformWord m) x table).map
      (fun r => (r.1,r.2.map (fun e => (address k e.1,e.2)))) =
    memoize (fun _ => uniformWord m) (address k x) (table.map fun e => (address k e.1,e.2)) := by
  exact memoize_map (⟨address k,address_injective k⟩ : Word ↪ Word) id
    (fun _ => uniformWord m) (fun _ => uniformWord m) (fun _ => (PMF.map_id _).symm) x table

theorem preserve (p : PRF.Params) (k : Word) (hk : k.length=p.keyLen) (q : Port)
    (s : Actual) (good : Sized (bounds p) s.2) (w : Word) (t : Actual)
    (hr : (w,t) ∈ (actual p false k q s).support) : Sized (bounds p) t.2 := by
  rcases q with ⟨j,x⟩
  have ports : j = 0 ∨ j = 1 := by omega
  rcases ports with rfl | rfl
  · rw [actual_zero] at hr
    by_cases hx : x.length ≤ p.inLen
    · simp only [ROMPRF.challenge,hx,ite_true,Bool.false_eq_true,ite_false,liftGame] at hr
      rw [prefix_law p k x hk hx s.2 good] at hr
      obtain ⟨r,hmem,e⟩ := (PMF.mem_support_map_iff ..).mp hr
      cases e
      exact (reply_size (bounds p) false (k++x) s.2 (by simp [bounds,hk,hx]) good r hmem).2
    · simp [ROMPRF.challenge,hx] at hr
      obtain ⟨_,rfl⟩ := hr; exact good
  · rw [actual_one] at hr
    obtain ⟨r,hmem,e⟩ := (PMF.mem_support_map_iff ..).mp hr
    cases e
    by_cases hx : x.length ≤ (bounds p).maxInput
    · exact (reply_size _ true x _ hx good r hmem).2
    · simp only [ROM.hash,hx,ite_false,PMF.mem_support_pure_iff] at hmem
      subst r
      exact good

theorem real_step (p : PRF.Params) (k : Word) (hk : k.length=p.keyLen) (q : Port)
    (s : Actual) (good : Sized (bounds p) s.2) :
    (actual p false k q s).map (fun r => (r.1,encodeState k r.2)) =
      step p.keyLen p.inLen p.outLen false k q (encodeState k s) := by
  rcases q with ⟨j,x⟩
  have ports : j = 0 ∨ j = 1 := by omega
  rcases ports with rfl | rfl
  · rw [actual_zero]
    by_cases hx : x.length ≤ p.inLen
    · have valid : (k++x).length ≤ (bounds p).maxInput := by simp [bounds,hk,hx]
      simp only [ROMPRF.challenge,hx,ite_true,Bool.false_eq_true,ite_false,liftGame]
      rw [prefix_law p k x hk hx s.2 good]
      simp [ROM.hash,show (k++x).length ≤ p.keyLen+p.inLen by simpa [bounds] using valid,
        step,hx,readKey,encodeState,record,PMF.map_comp,Function.comp_def,bounds,
        ← address_row k x,← renamed k (k++x),Prod.map_def,hk,hx]
    · simp [ROMPRF.challenge,step,hx]
  · rw [actual_one]
    by_cases hx : x.length ≤ p.keyLen+p.inLen
    · simp [liftGame,ROM.hash,bounds,hx,step,readKey,encodeState,record,PMF.map_comp,
        Function.comp_def,← renamed k x]
    · simp [liftGame,ROM.hash,bounds,hx,step,encodeState,record]

/-- Project an interleaved proof table onto one tagged domain. -/
def select (b : Bool) : Table → Table
  | [] => []
  | ([],_)::t => select b t
  | (tag::x,y)::t => if tag = b then (x,y)::select b t else select b t

theorem lookup_select (b : Bool) (x : Word) (t : Table) :
    (select b t).lookup x = t.lookup (b::x) := by
  induction t with
  | nil => rfl
  | cons pair t ih =>
    rcases pair with ⟨key,y⟩
    cases key with
    | nil => simpa [select,List.lookup] using ih
    | cons tag rest =>
      by_cases ht : tag=b
      · subst tag; simp [select,List.lookup,ih]
      · have hb : (b==tag)=false := beq_eq_false_iff_ne.mpr (Ne.symm ht)
        simp [select,ht,List.lookup,ih,hb]

def splitState (s : S) : Actual :=
  (select false s.1, {table := select true s.1,publicLog := s.2})

theorem ideal_step (p : PRF.Params) (k : Word) (q : Port) (s : S) :
    (step p.keyLen p.inLen p.outLen true k q s).map (fun r => (r.1,splitState r.2)) =
      actual p true k q (splitState s) := by
  rcases q with ⟨j,x⟩
  have ports : j = 0 ∨ j = 1 := by omega
  rcases ports with rfl | rfl
  · rw [actual_zero]
    by_cases hx : x.length ≤ p.inLen
    · cases eql : s.1.lookup (false::x) with
      | none =>
        simp [step,hx,readKey,ROMPRF.challenge,splitState,memoize,lookup_select,eql,
          PMF.map,PMF.bind_bind,Function.comp_def,select]
      | some y =>
        simp [step,hx,readKey,ROMPRF.challenge,splitState,memoize,lookup_select,eql]
    · simp [step,ROMPRF.challenge,hx]
  · rw [actual_one]
    by_cases hx : x.length ≤ p.keyLen+p.inLen
    · cases eql : s.1.lookup (true::x) with
      | none =>
        simp [step,hx,readKey,ROM.hash,bounds,splitState,memoize,lookup_select,eql,
          PMF.map,PMF.bind_bind,Function.comp_def,select,liftGame,record]
      | some y =>
        simp [step,hx,readKey,ROM.hash,bounds,splitState,memoize,lookup_select,eql,
          liftGame,record]
    · simp [step,hx,liftGame,ROM.hash,bounds,splitState,record]

theorem output_law (p : PRF.Params) (b : Bool) (A : Machine 2) :
    (ROMPRF.experiment (bounds p) p (secretPrefix p) b A).map Prod.fst =
    (experiment p.keyLen p.inLen p.outLen b A (PRF.paramsWord p)).map Prod.fst := by
  unfold ROMPRF.experiment experiment
  simp only [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have len : k.length = p.keyLen := BitString.mem_support_uniformList_iff.mp hk
  let P := A.machine.runOracle A.time (PRF.paramsWord p)
  cases b
  · have h := ProbOracleComp.runWith_map_state_of_invariant (actual p false k) _ (encodeState k)
      (fun s => Sized (bounds p) s.2) (preserve p k len) (real_step p k len) P ([],empty)
      (sized_empty _)
    have hm := congrArg (PMF.map Prod.fst) h
    simp only [PMF.map_comp,Function.comp_def] at hm
    exact hm
  · have h := ProbOracleComp.runWith_map_state _ (actual p true k) splitState (ideal_step p k) P ([],[])
    have hm := congrArg (PMF.map Prod.fst) h
    simp only [PMF.map_comp,Function.comp_def] at hm
    exact hm.symm

theorem win_eq {σ τ : Type} (μ : PMF (Word × σ)) (ν : PMF (Word × τ))
    (eq : μ.map Prod.fst = ν.map Prod.fst) : outputsOne μ = outputsOne ν := by
  have f {S : Type} (D : PMF (Word × S)) : outputsOne D = ((D.map Prod.fst) [true]).toReal := by
    unfold outputsOne prob
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    rfl
  rw [f,f,eq]

theorem bound (p : PRF.Params) (A : Machine 2) (Q : ℕ)
    (hq : Budget p.keyLen p.inLen p.outLen Q A (PRF.paramsWord p)) :
    |outputsOne (ROMPRF.experiment (bounds p) p (secretPrefix p) false A) -
      outputsOne (ROMPRF.experiment (bounds p) p (secretPrefix p) true A)| ≤ Q / (2:ℝ)^p.keyLen := by
  rw [win_eq _ _ (output_law p false A),win_eq _ _ (output_law p true A),abs_sub_comm]
  exact advantage_le _ _ _ Q A _ hq

theorem formed (p : PRF.Params) : ROMPRF.WellFormed (bounds p) p (secretPrefix p) := by
  intro k x hk hx r hr
  rw [prefix_law p k x hk hx empty (sized_empty _)] at hr
  exact (reply_size (bounds p) false _ empty (by simp [bounds,hk,hx]) (sized_empty _) r hr).1

theorem secure (p : PRF.Params) (hk : p.secBits ≤ p.keyLen) :
    ROMPRF.Secure (bounds p) p (secretPrefix p) := by
  intro A
  let P := fun b => outputsOne (ROMPRF.experiment (bounds p) p (secretPrefix p) b A)
  have range (b : Bool) : 0 ≤ P b ∧ P b ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    let μ := ROMPRF.experiment (bounds p) p (secretPrefix p) b A
    have h : μ.toOuterMeasure {r | r.1=[true]} ≤ 1 :=
      (μ.toOuterMeasure_mono (Set.subset_univ _)).trans
        (le_of_eq ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)))
    change (μ.toOuterMeasure {r | r.1=[true]}).toReal ≤ 1
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  have ha : |P false-P true| ≤ 1 := abs_le.mpr ⟨by linarith [(range false).1,(range true).2],
    by linarith [(range false).2,(range true).1]⟩
  have diff := bound p A A.time (budget_clock _ _ _ _ _)
  change |P false-P true| ≤ _ at diff
  have clock := (le_div_iff₀ (by positivity)).mp diff
  have pow : (2:ℝ)^p.secBits ≤ 2^p.keyLen := pow_le_pow_right₀ (by norm_num) hk
  change (2:ℝ)^p.secBits*(P false-P true)^2 ≤ A.cost
  calc _ ≤ (2:ℝ)^p.keyLen * |P false-P true| := by
            have small := mul_le_mul_of_nonneg_left ha (abs_nonneg (P false-P true))
            rw [mul_one,← sq, sq_abs] at small
            exact mul_le_mul pow small (sq_nonneg _) (by positivity)
       _ ≤ A.time := by linarith
       _ ≤ A.cost := by exact_mod_cast Nat.le_add_right A.time A.descLen
end Foundations.ROMPrefixBridge
