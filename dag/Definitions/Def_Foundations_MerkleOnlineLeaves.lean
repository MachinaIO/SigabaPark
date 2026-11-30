import Definitions.Def_Foundations_MerkleScheduledGame
import Definitions.Def_Foundations_MerkleSignatureLeaves

/-! # Online leaf sampling for stateless Merkle signatures

For the first Q message requests the signer draws a fresh independent depth-d
path. Later requests receive an exhaustion reply. The full adaptive transcript,
including private attacker randomness and the signing oracle state, has the
same distribution as consuming a pre-sampled independent leaf schedule. -/
namespace Foundations.MerkleOnlineLeaves
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreeOracle MerkleScheduledGame
variable {I K W C α σ : Type} [Fintype I] [Nonempty I]

def paths {d Q : ℕ} (xs : Fin Q → Fin d → I) := List.ofFn (fun i => List.ofFn (xs i))

noncomputable def online (d : ℕ) (A : User I K W C α) (Q : ℕ) : ProbOracleComp (SignReply I W K C) α :=
  match A with
  | .pure a => pure a
  | .liftBind (.inl n) k => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => online d (k i) Q
  | .liftBind (.inr m) k =>
    match Q with
    | 0 => online d (k none) 0
    | n+1 => do
      let coin ← ProbOracleComp.sample (ProbComp.uniform (Fin d → I))
      let p := List.ofFn coin
      let a ← ProbOracleComp.query (spec := SignReply I W K C) (m,p)
      online d (k (some (p,a))) n

theorem coupling (d : ℕ) (A : User I K W C α) (Q : ℕ)
    (O : (q : W × List I) → σ → PMF (PathSig K C × σ)) (st : σ) :
    ProbOracleComp.runWith O (online d A Q) st =
      (iid (uniformOfFintype (Fin d → I)) Q).bind fun t =>
        ProbOracleComp.runWith O (schedule A (paths t)) st := by
  induction A using ProbOracleComp.induction generalizing Q st with
  | pure a =>
    simp only [show online d (pure a : User I K W C α) Q = pure a from online.eq_1 ..]
    simp only [show ∀ t : Fin Q → Fin d → I, schedule (pure a : User I K W C α) (paths t) = pure a from fun _ => schedule.eq_1 ..]
    simp
  | sample_bind n k ih =>
    change ProbOracleComp.runWith O (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => online d (k i) Q) st =
      (iid _ Q).bind fun t => ProbOracleComp.runWith O (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => schedule (k i) (paths t)) st
    simp only [ProbOracleComp.runWith_sample_bind,ih]
    exact PMF.bind_comm ..
  | query_bind m k ih =>
    cases Q with
    | zero =>
      rw [iid,PMF.pure_bind]
      exact ih none 0 st |>.trans (by rw [iid,PMF.pure_bind];rfl)
    | succ Q =>
      let μ := uniformOfFintype (Fin d → I)
      change ProbOracleComp.runWith O (ProbOracleComp.sample (ProbComp.uniform (Fin d → I)) >>= fun p =>
        ProbOracleComp.query (spec := SignReply I W K C) (m,List.ofFn p) >>= fun a => online d (k (some (List.ofFn p,a))) Q) st =
        (μ.bind fun p => (iid μ Q).map (Fin.cons (α := fun _ : Fin (Q+1) => Fin d → I) p)).bind _
      simp only [ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.bind_bind,PMF.bind_map,Function.comp_def]
      apply bind_congr_on_support;intro p _
      have he (t : Fin Q → Fin d → I) : paths (Fin.cons p t) = List.ofFn p :: paths t := by simp [paths,List.ofFn_succ]
      simp only [he]
      change ProbOracleComp.runWith O (ProbOracleComp.query _ >>= _) st =
        (iid μ Q).bind fun t => ProbOracleComp.runWith O (ProbOracleComp.query (spec := SignReply I W K C) (m,List.ofFn p) >>= fun a => schedule (k (some (List.ofFn p,a))) (paths t)) st
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
      rw [PMF.bind_comm]
      apply bind_congr_on_support; intro z _
      exact ih _ Q z.2

end Foundations.MerkleOnlineLeaves
