import Definitions.Def_Foundations_OAEPSharedScripts
import Definitions.Def_Foundations_OAEPTDFPublicSearch
/-! The original OAEP+ challenge, decryption and public RO entries as
programs over the shared hash interface. The public port exposes the
full raw word and a challenge replay is rejected before unmasking. -/
namespace Foundations.OAEPSharedPorts
open SigabaNeo Cslib ROM OAEPPlusROM OAEPJournalInterpreter OAEPSharedScripts OAEPGuardedGame

noncomputable def bits (n : ℕ) : ProbComp Word := List.ofFn <$> ProbComp.uniform (Fin n → Bool)
theorem bits_law (n : ℕ) : (bits n).eval=uniformWord n := by
  simp [bits,ProbComp.eval_map,ProbComp.eval_uniform,uniformWord,BitString.uniformList]

noncomputable def fresh (sa : Bool) (w : Widths) (F : Word → Word) (m : Word) : Script Word := do
  let r ← ProbOracleComp.sample (bits w.seed)
  let x ← padScript sa w m r
  return F x

def openImage (sa : Bool) (w : Widths) (F I : Word → Word) (y : Word) : Script (Option Word) :=
  if F (I y)=y then readScript sa w (I y) else pure none

noncomputable def svc (sa : Bool) (w : Widths) (F I : Word → Word) (b : Bool)
    (q : Fin 3 × Word) (seen : List Word) : Script (Word × List Word) :=
  if q.1=2 then (fun y => (y,seen)) <$> ProbOracleComp.query (true,q.2)
  else if q.1=0 then
    match decodeArgs 2 q.2 with
    | some [m,n] => if m.length=w.msg ∧ n.length=w.msg then
        (fun y => (y,y::seen)) <$> fresh sa w F (if b then n else m)
      else pure ([],seen)
    | _ => pure ([],seen)
  else if q.2∈seen then pure ([],seen)
  else (fun m => (PKE.encResult m,seen)) <$> openImage sa w F I q.2

noncomputable def enc (sa : Bool) (w : Widths) (F : Word → Word) (m : Word) : ROM.Game Word := do
  let r ← StateT.lift (uniformWord w.seed)
  let x ← (if sa then saepPad else pad) w m r
  return F x
noncomputable def dec (sa : Bool) (w : Widths) (F I : Word → Word) (y : Word) : ROM.Game (Option Word) :=
  if F (I y)=y then (if sa then saepUnpad else unpad) w (I y) else pure none

theorem fresh_law (sa : Bool) (w : Widths) (F : Word → Word) (m : Word) (st : ROM.State) :
    lazyRun (params w) (fresh sa w F m) st=enc sa w F m st := by
  simp only [fresh,lazyRun,ProbOracleComp.runWith_sample_bind,bits_law,
    ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure]
  unfold enc
  simp only [StateT.bind,StateT.lift,StateT.pure,bind,pure,PMF.bind_bind,PMF.pure_bind]
  rw [ProbOracleComp.runWith_sample,bits_law,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support;intro r _
  rw [←lazy_seal];rfl

theorem open_law (sa : Bool) (w : Widths) (F I : Word → Word) (y : Word) (st : ROM.State) :
    lazyRun (params w) (openImage sa w F I y) st=dec sa w F I y st := by
  by_cases fit : F (I y)=y
  · simp only [openImage,dec,fit,ite_true,lazy_unseal]
  · simp [openImage,dec,fit,lazyRun];rfl

private theorem valid (w : Widths) (m n : Word) :
    (decide (m.length=w.msg) && decide (n.length=w.msg) && decide (m.length=n.length))=
      decide (m.length=w.msg ∧ n.length=w.msg) := by
  by_cases hm : m.length=w.msg <;> by_cases hn : n.length=w.msg <;> simp [hm,hn]

theorem lazy_ports (sa : Bool) (w : Widths) (F I : Word → Word) (b : Bool) (A : Machine 3) (x : Word)
    (st : List Word × ROM.State) :
    A.runWith (layered (params w) (svc sa w F I b)) x st=
      ROM.runAdversary (params w) A (scheme (fun m => decide (m.length=w.msg))
        (enc sa w F) (dec sa w F I) b) x st := by
  unfold ROM.runAdversary
  congr 1
  funext q s
  obtain ⟨op,req⟩ := q
  obtain ⟨seen,t⟩ := s
  fin_cases op
  · change (lazyRun _ (svc _ _ _ _ _ (0,req) seen) t).map pack=scheme (fun m => decide (m.length=w.msg)) (enc sa w F) (dec sa w F I) b (0,req) (seen,t)
    simp only [svc,scheme,PKE.encOp,show (0:Fin 3)≠2 by decide,ite_false,ite_true,valid,decide_eq_true_eq]
    generalize decodeArgs 2 req=args
    match args with
    | some [m,n] =>
      by_cases ok : m.length=w.msg ∧ n.length=w.msg
      · simp only [ok,true_and,ite_true,lazyRun,ProbOracleComp.runWith_map,PMF.map_comp]
        rw [←fresh_law];rfl
      · simp [ok,lazyRun,pack]
    | none | some [] | some [_] | some (_::_::_::_) => simp [lazyRun,pack]
  · change (lazyRun _ (svc _ _ _ _ _ (1,req) seen) t).map pack=scheme (fun m => decide (m.length=w.msg)) (enc sa w F) (dec sa w F I) b (1,req) (seen,t)
    by_cases replay : req∈seen <;>
      simp [svc,scheme,PKE.encOp,replay,lazyRun,pack,PMF.map_comp,←open_law] <;> rfl
  · change (lazyRun _ (svc _ _ _ _ _ (2,req) seen) t).map pack=ROM.liftGame (ROM.hash (params w) true req) (seen,t)
    simp [svc,lazyRun,pack,ROM.liftGame,PMF.map_comp];rfl

private theorem map_e {α β : Type} (p : Params) (t : ETable p) (f : α → β) (P : Script α) :
    eager p t (f <$> P)=(eager p t P).map f := OracleComp.interpret_map .. 

private theorem pure_e {α : Type} (p : Params) (t : ETable p) (a : α) :
    eager p t (pure a)=PMF.pure a := rfl

theorem fresh_e (sa : Bool) (w : Widths) (t : ETable (params w)) (F : Word → Word) (m : Word) :
    eager (params w) t (fresh sa w F m)=(uniformWord w.seed).map (fun r =>
      F (OAEPChecksumSearch.word sa (OAEPChecksumTables.g sa w t) (OAEPChecksumTables.h w t)
        (OAEPHonestChecks.sumAt w t) r m)) := by
  unfold eager fresh
  simp only [OracleComp.interpret_bind,ProbOracleComp.interpret_sample,OracleComp.interpret_pure,
    Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure]
  change (bits w.seed).eval.bind (fun r => (eager _ t (padScript sa w m r)).bind _) = _
  simp [bits_law,eager_seal,PMF.map,Function.comp_def]

theorem eager_ports (sa : Bool) (w : Widths) (t : ETable (params w)) (F I : Word → Word)
    (b : Bool) (q : Fin 3 × Word) (seen : List Word) :
    (eager (params w) t (svc sa w F I b q seen)).map (fun z => (z.1,z.2,t)) =
      OAEPChecksumTables.single sa w F I b q (seen,t) := by
  have pub : OAEPHonestChecks.fullRaw w (OAEPHonestChecks.rawAt w t) t q.2=raw (params w) t q.2 := by
    unfold OAEPHonestChecks.fullRaw
    split
    · rfl
    · by_cases fit : q.2.length≤(params w).maxInput <;> simp [raw,OAEPHonestChecks.rawAt,fit]
  unfold svc OAEPChecksumTables.single OAEPHonestChecks.honest
  split
  · simp [eager,ProbOracleComp.query,OracleComp.sumHandler,pub]
  split
  · generalize decodeArgs 2 q.2=args
    match args with
    | some [m,n] =>
      by_cases ok : m.length=w.msg ∧ n.length=w.msg
      · simp only [ok,and_self,ite_true,map_e,fresh_e,PMF.map_comp];rfl
      · simp [ok,pure_e]
    | none | some [] | some [_] | some (_::_::_::_) => simp [pure_e]
  · by_cases replay : q.2∈seen <;> by_cases image : F (I q.2)=q.2 <;>
      simp [openImage,replay,image,OAEPHonestChecks.honestDec,map_e,pure_e,eager_unseal]

end Foundations.OAEPSharedPorts
