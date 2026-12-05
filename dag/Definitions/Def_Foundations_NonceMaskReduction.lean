import Definitions.Def_Foundations_NonceDerivedGame
import Definitions.Def_Foundations_MultiKeyChallenge
import Definitions.Def_Foundations_Impl_CBC

/-! One call for each accepted fresh nonce, followed by local encryption. -/
namespace Foundations.NonceMaskReduction
open SigabaNeo Cslib FreshNonceHybrid
open NonceDerivedCipher (nonce)
open NonceCounterSchedule.Game (parse)
abbrev Program := DistinctECB.Game.Program
abbrev Local := Word → Word → ProbComp Word

noncomputable def action (p : NonceCipher.Params) (b : Bool) (localEnc : Local) (q : Query) :
    StateT (List (Fin (2^p.nonceLen))) Program Word := fun used =>
  match parse p b q with
  | none => pure ([],used)
  | some (i,m) => if i∈used then pure ([],used) else do
    let z ← ProbOracleComp.query (0,nonce p.nonceLen i)
    let w ← ProbOracleComp.sample (localEnc z m)
    return (w,i::used)

noncomputable def translate {α : Type} (p : NonceCipher.Params) (b : Bool) (enc : Local) (P : Program α) : StateT (List (Fin (2^p.nonceLen))) Program α :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun j used => (fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) (action p b enc)) P

theorem simulate {α : Type} (p : NonceCipher.Params) (b : Bool) (enc : Local) (f : Word → PMF Word)
    (P : Program α) (used : List (Fin (2^p.nonceLen))) :
    (ProbOracleComp.runWith (PRF.evalOracle p.nonceLen f) (translate p b enc P used) ()).map Prod.fst =
    ProbOracleComp.runWith (handler (parse p b) (fun i m => (f (nonce p.nonceLen i)).bind
      (fun z => ProbComp.eval (enc z m)))) P used := by
  induction P using ProbOracleComp.induction generalizing used with
  | pure a => change (ProbOracleComp.runWith _ (pure (a,used)) ()).map Prod.fst = _;simp
  | sample_bind j cont ih =>
    simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,OracleComp.interpret_query]
    change (ProbOracleComp.runWith _ ((((fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) >>= _)) ()).map Prod.fst = _
    rw [bind_map_left,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext fun x => ih x used)
  | query_bind q cont ih =>
    change (ProbOracleComp.runWith _ (action p b enc q used >>= _) ()).map Prod.fst = _
    rw [ProbOracleComp.runWith_bind,PMF.map_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    cases h : parse p b q with
    | none => simp only [action,handler,h,ProbOracleComp.runWith_pure,PMF.pure_bind];exact ih [] used
    | some z =>
      obtain ⟨i,m⟩ := z
      by_cases hu : i∈used
      · simp only [action,handler,h,if_pos hu,ProbOracleComp.runWith_pure,PMF.pure_bind];exact ih [] used
      simp only [action,handler,h,if_neg hu,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,PRF.evalOracle,nonce,PRF.funWord_length,
        ite_true,PMF.bind_map,PMF.map_bind,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
      apply congrArg _
      funext z
      apply congrArg _
      funext w
      exact ih w (i::used)

theorem calls {α : Type} (p : NonceCipher.Params) (b : Bool) (enc : Local) {P : Program α} {Q : ℕ}
    (bound : ProbOracleComp.IsQueryBounded P Q) (used : List (Fin (2^p.nonceLen))) :
    ProbOracleComp.IsQueryBounded (translate p b enc P used) Q := by
  induction bound generalizing used with
  | pure a j => exact .pure _ _
  | liftBind q cont j _ ih =>
    cases q with
    | inl k =>
      simp only [translate,OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.sumHandler,Sum.elim_inl]
      change OracleComp.IsCostBounded _ ((((fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin k)) >>= _)) j
      rw [bind_map_left]
      exact OracleComp.IsCostBounded.liftBind (.inl k) _ _ (fun a => ih a used)
    | inr q =>
      change OracleComp.IsCostBounded _ (action p b enc q used >>= _) (j+1)
      cases h : parse p b q with
      | none => simp only [action,h,pure_bind];exact (ih [] used).mono (Nat.le_succ _)
      | some v =>
        obtain ⟨i,m⟩ := v
        by_cases hu : i∈used
        · simp only [action,h,if_pos hu,pure_bind];exact (ih [] used).mono (Nat.le_succ _)
        simp only [action,h,if_neg hu,bind_assoc,pure_bind]
        refine OracleComp.IsCostBounded.liftBind (Sum.inr (0,nonce p.nonceLen i)) _ j (fun z => ?_)
        have hq := OracleComp.IsCostBounded.bind
          (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : Query => Word) (enc z m))
          (fun w => ih w (i::used))
        change ProbOracleComp.IsQueryBounded ((ProbOracleComp.sample (enc z m)) >>=
          fun w => translate p b enc ((pure w : Program _) >>= cont) (i::used)) j
        simp only [pure_bind]
        simpa only [Nat.zero_add] using hq

noncomputable def localCipher (p : Cipher.Params) (I : Impl Cipher.sig) (k m : Word) : ProbComp Word := do
  let M := I.machine Cipher.Alg.enc
  let y ← M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (encodeTuple [Cipher.paramsWord p,k,m])
  return (decodeTuple (Cipher.sig Cipher.Alg.enc).outputs.length y).getD 0 []

theorem local_cipher_law (p : Cipher.Params) (I : Impl Cipher.sig) (k m : Word) :
    ProbComp.eval (localCipher p I k m) = Cipher.enc p I k m := by
  simp only [localCipher,ProbComp.eval_bind,ProbComp.eval_pure,Cipher.enc,out1,Impl.run,PMF.map_comp,
    ← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  rfl

noncomputable def experiment (p : NonceCipher.Params) (b : Bool) (enc : Local)
    (law : PMF (Word → PMF Word)) (A : Machine 1) :=
  law.bind fun f => (ProbOracleComp.runWith (PRF.evalOracle p.nonceLen f)
    (translate p b enc (A.machine.runOracle A.time (NonceCipher.paramsWord p)) []) ()).map Prod.fst

theorem derived (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (law : PMF (Word → PMF Word))
    (b : Bool) (A : Machine 1) :
    experiment (NonceDerivedCipher.params s F E) b (localCipher E J) law A =
      NonceDerivedCipher.hybrid s F E J law b A := by
  simp only [experiment,simulate,local_cipher_law,NonceDerivedCipher.hybrid,Machine.runWith]
  rfl

end Foundations.NonceMaskReduction
