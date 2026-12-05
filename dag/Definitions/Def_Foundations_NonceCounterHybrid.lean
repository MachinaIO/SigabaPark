import Definitions.Def_Foundations_NonceCounterGame
import Definitions.Def_Foundations_DistinctECBQueryBound

namespace Foundations.NonceCounterSchedule.Game
open Cslib SigabaNeo Probability.PMF PRFOutputBlocks FreshNonceHybrid

def inputs (p : PRF.Params) (V L : ℕ) (hn : V*L ≤ 2^p.inLen) (i : Fin V) :=
  List.ofFn (fun j : Fin L => PRF.funWord (addresses p.inLen V L hn (finProdFinEquiv (i,j))))

noncomputable def reply (p : PRF.Params) (V L : ℕ) (hn : V*L ≤ 2^p.inLen)
    (f : List Bool → PMF (List Bool)) (i : Fin V) (x : List Bool) :=
  (collect p f (inputs p V L hn i)).map (OTP.xorWord x)

theorem ideal_reply (p : PRF.Params) (V L : ℕ) (hn : V*L ≤ 2^p.inLen)
    (f : PRF.Funs p.inLen p.outLen) (i : Fin V) (x : List Bool) :
    reply p V L hn (PRF.applyFun f) i x = pad (table p.inLen V L p.outLen hn f i) x := by
  rw [reply,fixed_collect _ _ _ (by
    intro y hy; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy; exact PRF.funWord_length _),PMF.pure_map]
  unfold pad
  congr 2
  change _ = PRF.funWord (flattenEquiv L p.outLen (fun j => f (addresses p.inLen V L hn (finProdFinEquiv (i,j)))))
  rw [flatten_eq]
  simp [inputs,List.map_ofFn,Function.comp_def,PRF.wordFun_funWord]

noncomputable def hybrid (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ)
    (hn : 2^p.nonceLen*L ≤ 2^F.inLen) (law : PMF (List Bool → PMF (List Bool))) (b : Bool) (A : Machine 1) :=
  law.bind fun f => A.runWith (handler (parse p b) (reply F _ L hn f)) (NonceCipher.paramsWord p) []

theorem ideal_hybrid (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ) (hn : 2^p.nonceLen*L ≤ 2^F.inLen)
    (b : Bool) (A : Machine 1) : hybrid p F L hn (PRF.idealFun F) b A =
      ideal p F.inLen L F.outLen hn b A := by
  rw [hybrid,PRF.idealFun,PMF.bind_map,ideal]
  apply congrArg _
  funext f
  simp only [Function.comp_apply]
  congr 1
  exact congrArg (handler (parse p b)) (funext fun i => funext fun x => ideal_reply F _ L hn f i x)

noncomputable def action (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ)
    (hn : 2^p.nonceLen*L ≤ 2^F.inLen) (b : Bool) (q : Query) :
    StateT (List (Fin (2^p.nonceLen))) DistinctECB.Game.Program (List Bool) := fun used =>
  match parse p b q with
  | none => pure ([],used)
  | some (i,x) => if i ∈ used then pure ([],used) else
      (fun w => (OTP.xorWord x w,i::used)) <$> queries (inputs F _ L hn i)

noncomputable def translate {α : Type} (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ)
    (hn : 2^p.nonceLen*L ≤ 2^F.inLen) (b : Bool) (P : DistinctECB.Game.Program α) :
    StateT (List (Fin (2^p.nonceLen))) DistinctECB.Game.Program α :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun j used => (fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) (action p F L hn b)) P

theorem translate_run {α : Type} (p : NonceCipher.Params) (F : PRF.Params) (L : ℕ)
    (hn : 2^p.nonceLen*L ≤ 2^F.inLen) (b : Bool) (f : List Bool → PMF (List Bool))
    (P : DistinctECB.Game.Program α) (used : List (Fin (2^p.nonceLen))) :
    ProbOracleComp.runWith (PRF.evalOracle F.inLen f) (translate p F L hn b P used) () =
      (ProbOracleComp.runWith (handler (parse p b) (reply F _ L hn f)) P used).map (·,()) := by
  induction P using ProbOracleComp.induction generalizing used with
  | pure a => change ProbOracleComp.runWith _ (pure (a,used)) () = _; simp [PMF.pure_map]
  | sample_bind j cont ih =>
    have hh : translate p F L hn b (ProbOracleComp.sample (ProbComp.unifFin j) >>= cont) used =
        (ProbOracleComp.sample (ProbComp.unifFin j) >>= fun x => translate p F L hn b (cont x) used) := by
      simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,
        OracleComp.interpret_query]
      change (((fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) >>= _) = _
      rw [bind_map_left];rfl
    rw [hh,ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    exact congrArg _ (funext fun x => ih x used)
  | query_bind q cont ih =>
    have hh : translate p F L hn b (ProbOracleComp.query q >>= cont) used =
        (action p F L hn b q used >>= fun z => translate p F L hn b (cont z.1) z.2) := by
      simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_query];rfl
    rw [hh,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind]
    cases h : parse p b q with
    | none => simpa [handler,action,h] using ih [] used
    | some v =>
      rcases v with ⟨i,x⟩
      by_cases hu : i ∈ used
      · simpa [handler,action,h,hu] using ih [] used
      simp only [handler,action,h,if_neg hu,ProbOracleComp.runWith_map,queries_run F f,reply,
        PMF.bind_map,Function.comp_def,PMF.map_comp]
      exact congrArg _ (funext fun y => ih (OTP.xorWord x y) (i::used))

end Foundations.NonceCounterSchedule.Game
