import Definitions.Def_Foundations_DistinctECBDomain
import Definitions.Def_Foundations_DistinctECBProgram

namespace Foundations.DistinctECB.Game
open Cslib SigabaNeo PRFOutputBlocks

def external : ℕ ⊕ (Fin 1 × List Bool) → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem queries_cost (xs : List (List Bool)) : OracleComp.IsCostBounded external (queries xs) xs.length := by
  induction xs with
  | nil => exact .pure _ _
  | cons x xs ih =>
    apply OracleComp.IsCostBounded.liftBind _ _ xs.length
    intro a
    rw [← bind_pure_comp]
    exact OracleComp.IsCostBounded.bind ih (fun _ => .pure _ 0)

theorem cost {α : Type} (n L : ℕ) (b : Bool) (P : Program α) (done : Bool) :
    OracleComp.IsCostBounded external (translate n L b P done) (if done then 0 else L) := by
  induction P using ProbOracleComp.induction generalizing done with
  | pure a => exact .pure _ _
  | sample_bind j cont ih =>
    rw [translate_sample]
    exact OracleComp.IsCostBounded.liftBind (.inl j) _ _ (fun a => ih a done)
  | query_bind q cont ih =>
    rw [translate_query]
    cases done
    · cases h : parse n L q.2 with
      | none => simpa [handle,h] using ih [] false
      | some z =>
        simp only [handle,h,Bool.false_eq_true,ite_false,bind_map_left,Function.comp_apply]
        have hb := OracleComp.IsCostBounded.bind (queries_cost (points (select z b))) (fun x => ih x true)
        apply hb.mono
        simpa [points] using parse_bound n L q.2 z h
    · simpa [handle] using ih [] true

noncomputable def program (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (b : Bool) (A : Machine 1) :=
  translate p.blockLen L b (A.machine.runOracle A.time (Cipher.paramsWord (publicParams s p L))) false

noncomputable def experiment (s : ℕ) (p : BlockCipher.Params) (L : ℕ)
    (law : PMF (List Bool → PMF (List Bool))) (b : Bool) (A : Machine 1) :=
  law.bind fun f => (ProbOracleComp.runWith (PRF.evalOracle p.blockLen f) (program s p L b A) ()).map Prod.fst

theorem experiment_eq (s : ℕ) (p : BlockCipher.Params) (L : ℕ)
    (law : PMF (List Bool → PMF (List Bool))) (b : Bool) (A : Machine 1) :
    experiment s p L law b A = hybrid s p L law b A := by
  unfold experiment hybrid program Machine.runWith
  apply congrArg _
  funext f
  rw [translate_run,PMF.map_comp]
  exact PMF.map_id _

end Foundations.DistinctECB.Game
