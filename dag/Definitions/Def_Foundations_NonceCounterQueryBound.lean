import Definitions.Def_Foundations_NonceCounterHybrid

namespace Foundations.NonceCounterSchedule.Game
open Cslib SigabaNeo PRFOutputBlocks

theorem cost {α : Type} (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ)
    (hn : 2^p.nonceLen*L ≤ 2^F.inLen) (b : Bool) {P : DistinctECB.Game.Program α} {Q : ℕ}
    (hQ : ProbOracleComp.IsQueryBounded P Q) (used : List (Fin (2^p.nonceLen))) :
    ProbOracleComp.IsQueryBounded (translate p F L hn b P used) (Q*L) := by
  induction hQ generalizing used with
  | pure a j => exact .pure _ _
  | liftBind q cont j _ ih =>
    cases q with
    | inl k =>
      simp only [translate,OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.sumHandler,Sum.elim_inl]
      change OracleComp.IsCostBounded _ ((((fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin k)) >>= _)) (j*L)
      rw [bind_map_left]
      exact OracleComp.IsCostBounded.liftBind (.inl k) _ _ (fun a => ih a used)
    | inr q =>
      simp only [translate,OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.sumHandler,Sum.elim_inr]
      change OracleComp.IsCostBounded _ (action p F L hn b q used >>= _) ((j+1)*L)
      cases h : parse p b q with
      | none =>
        simp only [action,h,pure_bind]
        exact (ih [] used).mono (Nat.mul_le_mul_right _ (Nat.le_succ _))
      | some v =>
        obtain ⟨i,x⟩ := v
        by_cases hu : i ∈ used
        · simp only [action,h,if_pos hu,pure_bind]
          exact (ih [] used).mono (Nat.mul_le_mul_right _ (Nat.le_succ _))
        simp only [action,h,if_neg hu,bind_map_left,Function.comp_apply]
        have hh := OracleComp.IsCostBounded.bind (DistinctECB.Game.queries_cost (inputs F _ L hn i))
          (fun y => ih (OTP.xorWord x y) (i::used))
        simpa only [translate,DistinctECB.Game.external,inputs,List.length_ofFn,Nat.add_mul,Nat.one_mul,Nat.add_comm] using hh

noncomputable def program (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ)
    (hn : 2^p.nonceLen*L ≤ 2^F.inLen) (b : Bool) (A : Machine 1) :=
  translate p F L hn b (A.machine.runOracle A.time (NonceCipher.paramsWord p)) []

noncomputable def experiment (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ)
    (hn : 2^p.nonceLen*L ≤ 2^F.inLen) (law : PMF (List Bool → PMF (List Bool))) (b : Bool) (A : Machine 1) :=
  law.bind fun f => (ProbOracleComp.runWith (PRF.evalOracle F.inLen f) (program p F L hn b A) ()).map Prod.fst

theorem experiment_eq (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ) (hn : 2^p.nonceLen*L ≤ 2^F.inLen)
    (law : PMF (List Bool → PMF (List Bool))) (b : Bool) (A : Machine 1) :
    experiment p F L hn law b A = hybrid p F L hn law b A := by
  unfold experiment hybrid program Machine.runWith
  apply congrArg _
  funext f
  rw [translate_run,PMF.map_comp]
  exact PMF.map_id _

theorem advantage (p : NonceCipher.Params) (F : PRF.Params) (I : Impl PRF.sig) (L : ℕ)
    (hn : 2^p.nonceLen*L ≤ 2^F.inLen) (hm : ∀ x, NonceCipher.IsMsg p x → x.length ≤ L*F.outLen) (A : Machine 1) :
    let real := fun b => outputsOne (hybrid p F L hn (PRF.realFun F I) b A)
    ∃ b : Bool, |real false-real true| ≤ 2*|outputsOne (experiment p F L hn (PRF.realFun F I) b A) -
      outputsOne (experiment p F L hn (PRF.idealFun F) b A)| := by
  let r := fun b => outputsOne (hybrid p F L hn (PRF.realFun F I) b A)
  let i := outputsOne (ideal p F.inLen L F.outLen hn false A)
  have ht := abs_sub_le (r false) i (r true)
  rw [abs_sub_comm i] at ht
  by_cases h : |r false-i| ≤ |r true-i|
  · refine ⟨true,?_⟩
    rw [experiment_eq,experiment_eq,ideal_hybrid,← ideal_equal _ _ _ _ _ hm]
    change |r false-r true| ≤ 2*|r true-i|
    linarith
  · refine ⟨false,?_⟩
    rw [experiment_eq,experiment_eq,ideal_hybrid]
    change |r false-r true| ≤ 2*|r false-i|
    linarith

end Foundations.NonceCounterSchedule.Game
