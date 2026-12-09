import Definitions.Def_Foundations_IDNativeReplay
import Definitions.Def_Foundations_ROM
/-! # Deterministic native verifiers for a single external ROM query
A one-query client whose observed query and answer function are fixed for all
constant-response tests has that behavior for every stateful oracle when its
private coin input is fixed to false. Freezing coins preserves exact cost. -/
namespace Foundations.FDHSingleQueryPin
open SigabaNeo Cslib Turing ROM IDNativeReplay
abbrev Q := Fin 1 × Word
abbrev V := fun _ : Q => Word
def pinTape {k : ℕ} {S : Type} (M : MultiTapePTM k Bool S (Fin 1)) : MultiTapePTM k Bool S (Fin 1) :=
  {M with tr := fun q inp work ans _ => M.tr q inp work ans false}
def machine (A : Machine 1) : Machine 1 :=
  {A with machine := pinTape A.machine}
theorem det (A : Machine 1) : (machine A).Deterministic := fun _ _ _ _ => rfl
theorem cost (A : Machine 1) : (machine A).cost=A.cost := rfl
def program (A : Machine 1) (b x : Word) := A.machine.runCoins baseAsk b x
private theorem force (A : Machine 1) (b x : Word) : program (machine A) b x=program A (List.replicate b.length false) x := by
  have cfg (bs : Word) (c : MultiTapeMachine.Config A.tapes Bool (Fin A.states) (Fin 1) x) :
      (pinTape A.machine).runConfigFromCoins baseAsk bs c=A.machine.runConfigFromCoins baseAsk (List.replicate bs.length false) c := by
    induction bs generalizing c with
    | nil => rfl
    | cons z bs ih =>
      simp only [List.length_cons,List.replicate_succ,MultiTapePTM.runConfigFromCoins_cons]
      have one : (pinTape A.machine).runConfigFrom (pure z) baseAsk 1 c =
          A.machine.runConfigFrom (pure false) baseAsk 1 c := by
        cases hs : c.tapes.state <;> simp [pinTape,MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,hs]
      rw [one]
      exact congrArg _ (funext ih)
  exact congrArg (Functor.map (fun c : MultiTapeMachine.Config A.tapes Bool (Fin A.states) (Fin 1) x => c.tapes.output)) (cfg b (A.machine.initialConfig x))

private theorem embed {S X : Type} (o : Q → StateT S PMF Word) (u : OracleComp V X) (s : S) :
    ProbOracleComp.runWith o (OracleComp.interpret (fun q : Q => ProbOracleComp.query (spec:=V) q) u) s =
      (OracleComp.interpret o u).run s := by
  induction u using OracleComp.induction generalizing s with
  | pure a => simp [OracleComp.interpret_pure,ProbOracleComp.runWith_pure]
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem average {S : Type} (A : Machine 1) (o : Q → StateT S PMF Word) (x : Word) (s : S) :
    A.runWith o x s=(uniformWord A.time).bind (fun b => (OracleComp.interpret o (program A b x)).run s) := by
  rw [IDNativeReplay.coins]
  apply congrArg (PMF.bind _)
  funext b
  have h := embed o (program A b x) s
  simp only [program,MultiTapePTM.interpret_runCoins,baseAsk,OracleComp.interpret_query] at h
  exact h

noncomputable def test (y : Word) (q : Q) (log : List Q) := PMF.pure (y,log++[q])
private def walk {X : Type} (C : OracleComp V X) (y : Word) := OracleComp.runWithAnswers y C []
private theorem traceLaw {X : Type} (C : OracleComp V X) (y : Word) (log : List Q) :
    (OracleComp.interpret (m:=StateT (List Q) PMF) (test y) C).run log =
      PMF.pure ((walk C y).1,log++(walk C y).2) := by
  induction C using OracleComp.induction generalizing log with
  | pure a => simp [walk,OracleComp.interpret_pure]
  | query_bind q k ih =>
    simp only [walk,OracleComp.runWithAnswers_query_bind] at *
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind]
    change (PMF.pure (y,log++[q])).bind _=_
    rw [PMF.pure_bind,ih]
    simp [List.append_assoc]

private theorem terminal {X : Type} (C : OracleComp V X) (a : X) (y : Word) (out : walk C y=(a,[])) : C=pure a := by
  induction C using OracleComp.induction with
  | pure z => have h : z=a := congrArg Prod.fst out;rw [h]
  | query_bind q k ih => have h := congrArg Prod.snd out;simp [walk] at h

private theorem once {X : Type} (C : OracleComp V X) (q : Q) (f : Word → X)
    (obs : ∀ y,walk C y=(f y,[q])) : C=f <$> OracleComp.query q := by
  induction C using OracleComp.induction with
  | pure a => have h := congrArg Prod.snd (obs []);simp [walk] at h
  | query_bind z k ih =>
    have one (y : Word) : z=q ∧ walk (k y) y=(f y,[]) := by
      have e := obs y
      simp [walk] at e ⊢
      exact ⟨e.2.1,Prod.ext e.1 e.2.2⟩
    obtain rfl := (one []).1
    have cont : k=fun y => pure (f y) := funext (fun y => terminal _ _ _ (one y).2)
    rw [cont,map_eq_bind_pure_comp];rfl

theorem run {S : Type} (A : Machine 1) (x : Word) (q : Q) (f : Word → Word)
    (tests : ∀ y,A.runWith (test y) x []=PMF.pure (f y,[q]))
    (O : Q → StateT S PMF Word) (s : S) :
    (machine A).runWith O x s=(O q s).map (Prod.map f id) := by
  let b := List.replicate A.time false
  have mem : b∈(uniformWord A.time).support := BitString.mem_support_uniformList_iff.mpr (by simp [b])
  have tree := once (program A b x) q f (by
    intro y
    have inTest : walk (program A b x) y∈(A.runWith (test y) x []).support := by
      rw [average]
      apply (PMF.mem_support_bind_iff ..).mpr
      refine ⟨b,mem,?_⟩
      rw [traceLaw,PMF.mem_support_pure_iff]
      exact Prod.ext rfl (by simp)
    rw [tests y,PMF.mem_support_pure_iff] at inTest;exact inTest)
  rw [average,←PMF.bind_const (uniformWord (machine A).time) ((O q s).map (Prod.map f id))]
  apply Probability.PMF.bind_congr_on_support
  intro bs hb
  rw [force,show bs.length=A.time from BitString.length_of_mem_support_uniformList hb,show List.replicate A.time false=b from rfl,tree,
    OracleComp.interpret_map,OracleComp.interpret_query]
  rfl
end Foundations.FDHSingleQueryPin
