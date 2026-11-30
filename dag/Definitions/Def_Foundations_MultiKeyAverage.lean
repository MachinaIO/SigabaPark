import Definitions.Def_Foundations_MultiKeyReduction
import CslibFrontier.Probability.PMF.Expect

namespace Foundations.MultiKeyChallenge
open Cslib SigabaNeo Probability.PMF

theorem one_call {α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (Q j : ℕ)
    (P : Program α) (i : ℕ) : ProbOracleComp.IsQueryBounded (translate p I Q j P i) (if i ≤ j then 1 else 0) := by
  induction P using ProbOracleComp.induction generalizing i with
  | pure a => exact .pure _ _
  | sample_bind n cont ih =>
    rw [translate_sample]
    exact OracleComp.IsCostBounded.liftBind (.inl n) _ _ (fun a => ih a i)
  | query_bind q cont ih =>
    rw [translate_query]
    by_cases hi : i < Q
    · cases hp : pair p q with
      | none =>
        simp only [action,if_pos hi,hp,pure_bind]
        exact (ih [] _).mono (by split_ifs <;> omega)
      | some xy =>
        by_cases he : i = j
        · subst i
          simp only [action,if_pos hi,hp,if_pos rfl,bind_map_left,ite_true,le_refl]
          refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query q) (m := 0) ?_
          intro a
          simpa using ih a (j+1)
        · simp only [action,if_pos hi,hp,if_neg he,bind_map_left]
          have h := OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample (draw p I (msg (decide (j ≤ i)) xy)))
            (fun a => ih a (i+1))
          exact h.mono (by split_ifs <;> omega)
    · simpa [action,hi] using ih [] i

/-- Sample the challenge position before running the submitted adversary. -/
noncomputable def average (p : Cipher.Params) (I : Impl Cipher.sig) (N : ℕ) (A : Machine 1) : Program (Word × ℕ) := do
  let j ← ProbOracleComp.sample (ProbComp.uniform (Fin (N+1)))
  program p I (N+1) j A

theorem average_calls (p : Cipher.Params) (I : Impl Cipher.sig) (N : ℕ) (A : Machine 1) :
    ProbOracleComp.IsQueryBounded (average p I N A) 1 := by
  unfold average program
  exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform (Fin (N+1))))
    (fun j => one_call p I (N+1) j.val (A.machine.runOracle A.time (Cipher.paramsWord p)) 0)

noncomputable def reduced (p : Cipher.Params) (I : Impl Cipher.sig) (N : ℕ) (A : Machine 1) (b : Bool) :=
  (uniformWord p.keyLen).bind fun k =>
    (ProbOracleComp.runWith (Cipher.ssOracle p I b k) (average p I N A) false).map Prod.fst

theorem mixture (p : Cipher.Params) (I : Impl Cipher.sig) (N : ℕ) (A : Machine 1) (b : Bool) :
    reduced p I N A b = (uniformOfFintype (Fin (N+1))).bind fun j => game p I (N+1) (cut j b) A := by
  simp only [reduced,average,ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.map_bind]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun j => adjacent p I (N+1) j A b)

theorem probability {σ : Type} (d : PMF (Word × σ)) : outputsOne d = ((d.map Prod.fst) [true]).toReal := by
  rw [outputsOne,prob,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  rfl

theorem mean {σ : Type} (N : ℕ) (f : Fin (N+1) → PMF (Word × σ)) :
    outputsOne ((uniformOfFintype (Fin (N+1))).bind f) = (∑ j,outputsOne (f j))/(N+1 : ℕ) := by
  simp only [probability,PMF.map_bind,toReal_uniformOfFintype_bind_apply,Fintype.expect_eq_sum_div_card,
    Fintype.card_fin]

theorem exact_loss (p : Cipher.Params) (I : Impl Cipher.sig) (N : ℕ) (A : Machine 1) :
    |outputsOne (game p I (N+1) (N+1) A) - outputsOne (game p I (N+1) 0 A)| =
      (N+1 : ℕ)*|outputsOne (reduced p I N A false) - outputsOne (reduced p I N A true)| := by
  let a := fun j => outputsOne (game p I (N+1) j A)
  have ht : (∑ j : Fin (N+1), (a (j.val+1) - a j.val)) = a (N+1) - a 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => a (j+1)-a j) (N+1)]
    exact Finset.sum_range_sub a (N+1)
  rw [mixture,mixture,mean,mean]
  simp only [cut,Bool.false_eq_true,ite_false,ite_true,← sub_div,← Finset.sum_sub_distrib]
  change |a (N+1)-a 0| = _ * |(∑ j : Fin (N+1), (a (j.val+1)-a j.val))/_|
  rw [ht,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (N+1 : ℕ))]
  field_simp

end Foundations.MultiKeyChallenge
