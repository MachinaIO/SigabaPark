import Definitions.Def_Foundations_VerificationSelector

/-! # A linear verification-query loss for a native MAC adversary
There is one signing-only program for each possible external query slot.
All the selected programs are independent of the key. -/
namespace Foundations.VerificationQueryBound
open SigabaNeo Cslib VerificationReplay VerificationSelector
open scoped ENNReal

theorem weighted {Z : Type} (μ : PMF Z) (g : ℕ → Z → PMF Bool) (T : ℕ) :
    (∑ i ∈ Finset.range T, (μ.bind (g i)) true) =
      ∑' z, μ z * ∑ i ∈ Finset.range T, g i z true := by
  simp only [PMF.bind_apply,Finset.mul_sum]
  exact (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm

theorem program (p : MAC.Params) (I : Impl MAC.sig) (k : W) (a : Pgm) (s : Signed)
    (T : ℕ) (limit : a.IsQueryBounded T) :
    flag (step p I k) true a s false true ≤ ∑ i ∈ Finset.range T, test p I k a s i true := by
  induction a generalizing s T with
  | pure => simp [flag]
  | liftBind op cont ih =>
    rw [ProbOracleComp.IsQueryBounded,OracleComp.IsCostBounded.liftBind_iff] at limit
    cases op with
    | inl n =>
      have sample (i : ℕ) : test p I k (.liftBind (.inl n) cont) s i =
          (ProbComp.eval (ProbComp.unifFin n)).bind fun v => test p I k (cont v) s i := by
        unfold test; rw [selectQuery]
        change ((ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) _).bind _) = _
        rw [ProbOracleComp.runWith_sample_bind,PMF.bind_bind]
      simp only [sample]
      rw [weighted]
      unfold flag
      change ((ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) _).map _) true ≤ _
      rw [ProbOracleComp.runWith_sample_bind,PMF.map_bind,PMF.bind_apply]
      apply ENNReal.tsum_le_tsum;intro v
      exact mul_le_mul_of_nonneg_left (ih v s T (by simpa using limit.2 v)) zero_le
    | inr q =>
      cases T with
      | zero => exact False.elim (by have h := limit.1; change 1 ≤ 0 at h;omega)
      | succ t =>
        rw [Finset.sum_range_succ']
        simp only [delay]
        rw [weighted]
        let D := step p I k q s
        have first := immediate p I k q cont s
        apply le_trans _ (add_le_add (le_refl _) first)
        change flag _ true (.liftBind (.inr q) cont) s false true ≤ _ + ((D.map (fun z => z.2.2)) true)
        rw [PMF.map_apply]
        unfold flag
        change (((oracle (step p I k) true q (s,false)).bind _).map _) true ≤ _
        simp only [oracle,PMF.bind_map,Function.comp_def,PMF.map_bind,PMF.bind_apply]
        rw [← ENNReal.tsum_add]
        apply ENNReal.tsum_le_tsum
        rintro ⟨w,s',b⟩
        cases b with
        | false =>
          simp only [Prod.fst,Prod.snd,Bool.true_and,Bool.false_or,Bool.false_eq_true,Bool.true_eq_false,ite_false,deny] 
          change D (w,s',false) * flag (step p I k) true (cont w) s' false true ≤
            D (w,s',false) * (∑ i ∈ Finset.range t, test p I k (cont w) s' i true) + 0
          rw [add_zero]
          exact mul_le_mul_of_nonneg_left (ih w s' t (by simpa using limit.2 w)) zero_le
        | true =>
          simp only [Prod.fst,Prod.snd,Bool.true_and,Bool.false_or,ite_true,deny,ite_self] 
          change D (w,s',true) * flag (step p I k) true (cont (encBit false)) s' true true ≤
            _ + D (w,s',true)
          rw [absorbing,PMF.pure_apply_self,mul_one]
          exact le_add_self

theorem uses (p : MAC.Params) (a : Pgm) (s : Signed) (i : ℕ) :
    (selectQuery p a s i).IsQueryBounded i := by
  induction a generalizing s i with
  | pure => exact .pure _ _
  | liftBind op cont ih =>
    cases op with
    | inl n =>
      exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun v => by
        simpa using ih v s i⟩
    | inr q =>
      cases i with
      | zero => exact .pure _ _
      | succ i =>
        simp only [selectQuery]
        split
        · split
          · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.succ_le_succ (Nat.zero_le i),fun t => by
              simpa using ih t (s++[(q.2,t)]) i⟩
          · exact (ih [] s i).mono (Nat.le_succ i)
        · exact (ih _ s i).mono (Nat.le_succ i)

theorem native_bound (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) :
    let a := A.machine.runOracle A.time (MAC.paramsWord p)
    (∀ j, (selectQuery p a [] j).IsQueryBounded j) ∧
    MAC.vqExp p I A true ≤ ∑ j ∈ Finset.range A.time,
      ((uniformWord p.keyLen).bind fun k => test p I k a [] j) true := by
  dsimp only
  refine ⟨uses p _ [],?_⟩
  rw [VerificationReplay.law,PMF.bind_apply,weighted]
  apply ENNReal.tsum_le_tsum
  intro k
  exact mul_le_mul_of_nonneg_left (program p I k _ [] A.time (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1) zero_le

end Foundations.VerificationQueryBound
