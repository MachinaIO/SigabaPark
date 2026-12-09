import Definitions.Def_Foundations_RejectionGuessBound

/-! CI-wrapper state machine for Theorem 9.1. The fixed decryption slot stores
its ciphertext and freezes the encryption host. The original adversary may
continue to run, but neither the candidate nor the host history can change.
The final extraction consequently has the stopped picker's law. -/
namespace Foundations.RejectionFrozen
open SigabaNeo Cslib RejectionGuess RejectionRouter AuthenticatedRejection

abbrev Private := History × (ℕ ⊕ W)

def result (s : Private) : Option W :=
  match s.2 with
  | .inl _ => none
  | .inr w => some w

noncomputable def relay {σ : Type} (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) :
    Q → StateT (Private × σ) PMF W := fun q ((cs,phase),u) =>
  match phase with
  | .inr c => PMF.pure ([],(cs,.inr c),u)
  | .inl j =>
    if q.1 = 0 then
      if one = true ∧ cs ≠ [] then PMF.pure ([],(cs,.inl j),u) else
        match CPACipher.lorPair p b q.2 with
        | none => PMF.pure ([],(cs,.inl j),u)
        | some m => (O (0,m) u).map fun r => (r.1,(r.1 :: cs,.inl j),r.2)
    else match j with
      | 0 => PMF.pure ([],(cs,.inr q.2),u)
      | j+1 => PMF.pure (rejectWord cs q.2,(cs,.inl j),u)

def extract {α σ : Type} (r : α × Private × σ) : Option W × σ := (result r.2.1,r.2.2)

theorem frozen {α σ : Type} (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (P : Program α) (cs : History) (c : W) (u : σ) :
    (ProbOracleComp.runWith (relay p one b O) P ((cs,.inr c),u)).map extract =
      PMF.pure (some c,u) := by
  induction P using ProbOracleComp.induction with
  | pure a => simp [extract,result]
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    simp only [ih,PMF.bind_const]
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    simpa [relay] using ih []

theorem equivalent {α σ : Type} (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (P : Program α) (cs : History) (j : ℕ) (u : σ) :
    (ProbOracleComp.runWith (relay p one b O) P ((cs,.inl j),u)).map extract =
      ProbOracleComp.runWith O (picker p one b P cs j) u := by
  induction P using PFunctor.FreeM.induction generalizing cs j u with
  | pure a =>
    change (ProbOracleComp.runWith _ (pure a : Program _) _).map extract =
      ProbOracleComp.runWith O (pure none) u
    simp [extract,result]
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · rw [Split.runWith_liftBind_inl,PMF.map_bind,picker.eq_2]
      have h : ProbOracleComp.runWith O
            (OracleComp.query (Sum.inl n) >>= fun i => picker p one b (cont i) cs j) u =
          (ProbComp.unifOracle n).bind (fun i => ProbOracleComp.runWith O (picker p one b (cont i) cs j) u) :=
        Split.runWith_liftBind_inl _ _ _ _
      rw [h]
      exact congrArg _ (funext fun i => ih i cs j u)
    · rw [Split.runWith_liftBind_inr]
      simp only [relay]
      by_cases he : q.1 = 0
      · have h0 : picker p one b (.liftBind (.inr q) cont) cs j =
              (if one = true ∧ cs ≠ [] then picker p one b (cont []) cs j else
               match CPACipher.lorPair p b q.2 with
               | none => picker p one b (cont []) cs j
               | some m => ProbOracleComp.query (0,m) >>= fun c => picker p one b (cont c) (c::cs) j) := by
          cases j <;> first | rw [picker.eq_3,if_pos he] | rw [picker.eq_4,if_pos he]
          all_goals cases one <;> cases cs <;> simp <;> cases CPACipher.lorPair p b q.2 <;> rfl
        rw [h0]
        simp only [he,ite_true]
        split
        · simpa only [PMF.pure_bind] using ih [] cs j u
        · cases hh : CPACipher.lorPair p b q.2 with
          | none => simpa only [PMF.pure_bind] using ih [] cs j u
          | some m =>
            rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.bind_map,PMF.map_bind]
            exact congrArg _ (funext fun r => ih r.1 (r.1 :: cs) j r.2)
      · simp only [he,ite_false]
        cases j with
        | zero =>
          rw [picker.eq_3,if_neg he,ProbOracleComp.runWith_pure,PMF.pure_bind]
          exact frozen _ _ _ _ _ _ _ _
        | succ j =>
          rw [picker.eq_4,if_neg he,PMF.pure_bind]
          exact ih _ cs j u

end Foundations.RejectionFrozen
