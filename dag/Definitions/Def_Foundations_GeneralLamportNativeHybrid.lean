import Definitions.Def_Foundations_GeneralLamportNativePosition
import CslibFrontier.Languages.Probabilistic.Oracle.RunState

/-! The native signature game in the two PRF worlds. The distinguisher
queries each index once, retains all replies, then runs the original native
signature adversary. Restricting a uniform function to the distinct public
points gives an independent table of words. -/
namespace Foundations.GeneralLamport.Native.Hybrid
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Position (Idx)
abbrev Bits (a : Config) := Fin a.p.outLen → Bool
abbrev Table (a : Config) := Idx a → Bits a

def words (a : Config) (t : Table a) : Idx a → W := PRF.funWord ∘ t
noncomputable def ideal (a : Config) (A : Machine 1) :=
  (Probability.PMF.uniformOfFintype (Table a)).bind (fun t => tableGame a A (List.ofFn (words a t)))

def queryList : List W → ProbOracleComp (fun _ : Fin 1 × W => W) (List W)
  | [] => pure []
  | x::xs => ProbOracleComp.query (spec := fun _ : Fin 1 × W => W) (0,x) >>= fun v =>
      (v::·) <$> queryList xs

def handler (a : Config) (ans : W → W) (q : Fin 1 × W) : StateT Log ProbComp W := fun log =>
  if Signature.IsMsg a.q q.2 ∧ (some 1 : Option ℕ).all (fun n => decide (log.length<n))=true then
    pure (ans q.2, log++[(q.2,ans q.2)])
  else pure ([],log)

theorem handler_eval (a : Config) (ans : W → W) (q : Fin 1 × W) (s : Log) :
    ProbComp.eval (handler a ans q s) = Position.withAnswer a ans q s := by
  unfold handler Position.withAnswer;split_ifs <;> rfl

noncomputable def tableProgram (a : Config) (A : Machine 1) (vs : List W) : ProbComp Bool :=
  let ys := vs.map a.f
  let ans := fun m => encodeTuple (select (mask (a.P m)) vs)
  score a ys <$> ((A.machine.runOracle A.time (encodeTuple [Signature.paramsWord a.q,encodeTuple ys])).runState
    (handler a ans)).run []

theorem table_eval (a : Config) (A : Machine 1) (vs : List W) :
    ProbComp.eval (tableProgram a A vs)=tableGame a A vs := by
  simp only [tableProgram,ProbComp.eval_map,ProbOracleComp.eval_runState,handler_eval]
  rfl

noncomputable def distinguish (a : Config) (A : Machine 1) :=
  queryList a.ids >>= fun vs => ProbOracleComp.sample (tableProgram a A vs)

theorem queryList_run (p : PRF.Params) (g : W → PMF W) (f : W → W) (xs : List W)
    (h : ∀ x∈xs,g x=PMF.pure (f x)) (hw : ∀ x∈xs,x.length=p.inLen) :
    ProbOracleComp.runWith (PRF.evalOracle p.inLen g) (queryList xs) ()=PMF.pure (xs.map f,()) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [queryList,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    simp [PRF.evalOracle,hw x (.head ..),h x (.head ..),ProbOracleComp.runWith_map,
      ih (fun z hz => h z (.tail _ hz)) (fun z hz => hw z (.tail _ hz)),PMF.pure_map]

noncomputable def world (a : Config) (A : Machine 1) (law : PMF (W → PMF W)) :=
  law.bind fun g => (ProbOracleComp.runWith (PRF.evalOracle a.p.inLen g) (distinguish a A) ()).map Prod.fst

theorem run (a : Config) (A : Machine 1) (g : W → PMF W) (f : W → W) (hg : ∀ x∈a.ids,g x=PMF.pure (f x)) :
    (ProbOracleComp.runWith (PRF.evalOracle a.p.inLen g) (distinguish a A) ()).map Prod.fst =
      tableGame a A (a.ids.map f) := by
  rw [distinguish,ProbOracleComp.runWith_bind,queryList_run a.p g f _ hg a.inputs,PMF.pure_bind,
    ProbOracleComp.runWith_sample,table_eval,PMF.map_comp]
  exact PMF.map_id _

theorem real_world (a : Config) (A : Machine 1) : world a A (PRF.realFun a.p a.I) =
    (Signature.forgeExp a.q a.impl (some 1) A).map (outcomeBit a.q) := by
  rw [world,PRF.realFun,PMF.bind_map,forgery_game]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  exact run a A _ (a.F k) (a.evaluates k (BitString.length_of_mem_support_uniformList hk))

def points (a : Config) : Idx a ↪ (Fin a.p.inLen → Bool) where
  toFun i := PRF.wordFun a.p.inLen (a.ids.get i)
  inj' := by
    intro i j h
    have len (i : Idx a) := a.inputs _ (a.ids.get_mem i)
    have inv (i : Idx a) : PRF.funWord (PRF.wordFun a.p.inLen (a.ids.get i))=a.ids.get i := by
      have H := PRF.funWord_wordFun (a.ids.get i)
      change PRF.funWord (PRF.wordFun a.p.inLen (a.ids.get i))=a.ids.get i
      rw [← len i];exact H
    have H := congrArg PRF.funWord h
    rw [inv i,inv j] at H
    exact a.distinct.get_inj_iff.mp H

theorem ideal_world (a : Config) (A : Machine 1) : world a A (PRF.idealFun a.p)=ideal a A := by
  unfold world PRF.idealFun ideal
  rw [PMF.bind_map]
  let e := points a
  have hr := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Bits a) e
  rw [← hr,PMF.bind_map]
  congr 1
  funext f
  change (ProbOracleComp.runWith _ _ ()).map Prod.fst=_
  rw [run a A (PRF.applyFun f) (fun x => PRF.funWord (f (PRF.wordFun a.p.inLen x))) (fun x _ => rfl)]
  congr 1
  exact (congrArg (List.map (fun x => PRF.funWord (f (PRF.wordFun a.p.inLen x)))) (List.ofFn_get a.ids).symm).trans (List.map_ofFn ..)

end Foundations.GeneralLamport.Native.Hybrid
