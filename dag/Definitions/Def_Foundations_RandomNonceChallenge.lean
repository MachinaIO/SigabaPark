import Definitions.Def_Foundations_RandomNonceOnline

/-! PRF oracle program for the native randomized derived-key cipher. -/
namespace Foundations.RandomNonceChallenge
open SigabaNeo Cslib
open FreshNonceHybrid (Word Query)
open RandomNonceCipher (params)
open NonceMaskReduction (Program localCipher local_cipher_law)
open RandomNonceOnline (Pair respond online tableGame)
open Probability.PMF

noncomputable def handle (E : Cipher.Params) (J : Impl Cipher.sig) (v : ℕ) (b : Bool) (q : Query) : Program Word :=
  match CPACipher.lorPair E b q.2 with
  | none => pure []
  | some m => do
    let z ← ProbOracleComp.sample (BitString.sampleList v)
    let key ← ProbOracleComp.query (0,z)
    let c ← ProbOracleComp.sample (localCipher E J key m)
    return encodeTuple [z,c]

noncomputable def answer (E : Cipher.Params) (J : Impl Cipher.sig) (v : ℕ) (f : Word → PMF Word) (m : Word) :=
  (uniformWord v).bind fun z => (f z).bind fun key => (Cipher.enc E J key m).map (fun c => encodeTuple [z,c])

theorem reply (E : Cipher.Params) (J : Impl Cipher.sig) (v : ℕ) (b : Bool) (f : Word → PMF Word) (q : Query) :
    ProbOracleComp.runWith (PRF.evalOracle v f) (handle E J v b q) () =
    CPACipher.cpaOracle E (answer E J v f) b q () := by
  cases h : CPACipher.lorPair E b q.2 with
  | none => simp [handle,CPACipher.cpaOracle,h]
  | some m =>
    simp only [handle,CPACipher.cpaOracle,h,answer,ProbOracleComp.runWith_sample_bind,BitString.eval_sampleList,
      PMF.map_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,
      PMF.bind_map,ProbOracleComp.runWith_pure,PMF.pure_bind,Function.comp_def,local_cipher_law]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    have hl := BitString.length_of_mem_support_uniformList hz
    simp [PRF.evalOracle,hl,ProbOracleComp.runWith_sample_bind,local_cipher_law,PMF.map_comp,Function.comp_def,← PMF.bind_pure_comp]

noncomputable def lift {α : Type} (E : Cipher.Params) (J : Impl Cipher.sig) (v : ℕ) (b : Bool) (P : Program α) :
    Program α := OracleComp.interpret (OracleComp.sumHandler
      (fun j => ProbOracleComp.sample (ProbComp.unifFin j)) (handle E J v b)) P

theorem lift_run {α : Type} (E : Cipher.Params) (J : Impl Cipher.sig) (v : ℕ) (b : Bool) (f : Word → PMF Word)
    (P : Program α) : ProbOracleComp.runWith (PRF.evalOracle v f) (lift E J v b P) () =
      ProbOracleComp.runWith (CPACipher.cpaOracle E (answer E J v f) b) P () := by
  induction P using ProbOracleComp.induction with
  | pure a => simp [lift]
  | sample_bind j cont ih =>
    simp only [lift,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,
      OracleComp.interpret_query,ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    simp only [lift,OracleComp.interpret_bind,ProbOracleComp.interpret_query,OracleComp.sumHandler,
      Sum.elim_inr,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,reply]
    exact congrArg _ (funext fun x => ih x.1)

theorem handle_calls (E : Cipher.Params) (J : Impl Cipher.sig) (v : ℕ) (b : Bool) (q : Query) :
    ProbOracleComp.IsQueryBounded (handle E J v b q) 1 := by
  cases h : CPACipher.lorPair E b q.2 with
  | none => simp only [handle,h];exact .pure _ _
  | some m =>
    simp only [handle,h]
    refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m := 1) (fun z => ?_)
    refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (m := 0) (fun key => ?_)
    exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m := 0) (fun c => .pure _ _)

theorem lift_calls {α : Type} (E : Cipher.Params) (J : Impl Cipher.sig) (v : ℕ) (b : Bool) {P : Program α} {Q : ℕ}
    (h : ProbOracleComp.IsQueryBounded P Q) : ProbOracleComp.IsQueryBounded (lift E J v b P) Q := by
  apply h.interpret
  rintro (j|q)
  · exact ProbOracleComp.IsQueryBounded.sample _
  · exact handle_calls ..

noncomputable def experiment (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (b : Bool)
    (A : Machine 1) (mask : PMF (Word → PMF Word)) :=
  mask.bind fun f => ProbOracleComp.runWith (PRF.evalOracle F.inLen f) (lift E J F.inLen b
    (A.machine.runOracle A.time (Cipher.paramsWord (params s F E)))) ()

theorem real (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig) (b : Bool)
    (A : Machine 1) (hf : PRF.WellFormed F I) :
    experiment s F E J b A (PRF.realFun F I) = CPACipher.cpaExp (params s F E)
      (Cipher.enc (params s F E) (RandomNonceCipher.impl s F E I J)) b A := by
  rw [experiment,PRF.realFun,PMF.bind_map,CPACipher.cpaExp]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hl := BitString.length_of_mem_support_uniformList hk
  dsimp only [Function.comp_apply]
  rw [lift_run]
  unfold Machine.runWith
  congr 1
  funext q st
  have eqpair : CPACipher.lorPair (params s F E) b q.2 = CPACipher.lorPair E b q.2 := rfl
  simp only [CPACipher.cpaOracle,eqpair]
  cases h : CPACipher.lorPair E b q.2 with
  | none => rfl
  | some m =>
    obtain ⟨x,y,_,hx,hy,hm⟩ := CTRR.lorPair_some E h
    have mb : Cipher.IsMsg E m := by rw [hm];split <;> assumption
    dsimp only
    rw [RandomNonceCipher.enc s F E I J hf _ _ hl mb]
    simp [answer,CTRI.eval_eq_outF,NonceDerivedCipher.key]

theorem ideal (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (b : Bool) (A : Machine 1) :
    experiment s F E J b A (PRF.idealFun F) =
      tableGame F.inLen F.outLen (respond E J F.inLen F.outLen b) A (Cipher.paramsWord (params s F E)) := by
  rw [experiment,PRF.idealFun,PMF.bind_map,tableGame]
  apply congrArg _
  funext f
  dsimp only [Function.comp_apply]
  rw [lift_run]
  unfold online Machine.runWith
  congr 1
  funext q st
  cases h : CPACipher.lorPair E b q.2 with
  | none => simp [CPACipher.cpaOracle,h,respond]
  | some m =>
    simp only [CPACipher.cpaOracle,h,answer,respond,uniformWord,BitString.uniformList,PMF.bind_map,PMF.map_bind,
      PRF.applyFun,PRF.wordFun_funWord,PMF.pure_bind,PMF.map_comp,Function.comp_def]
    apply congrArg _
    funext x
    change PMF.map _ (Cipher.enc E J (PRF.funWord (f (PRF.wordFun _ (PRF.funWord x)))) m) = _
    rw [PRF.wordFun_funWord]
    rfl

end Foundations.RandomNonceChallenge
