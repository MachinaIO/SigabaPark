import Definitions.Def_Foundations_OPRFOneMoreStateDriver

/-! # Adaptive replay with a fuel-indexed representation invariant
At each reached request a joint transition supplies an identical reply to both
tapes. Only supported successors must preserve the representation. Terminal
continuations may read the actual output word and the two private states. -/
namespace Foundations.ROMReachableReplay
open SigabaNeo Cslib Turing MultiTapeMachine ROM
variable {ops : ℕ} {Z S T Y : Type}

abbrev Host (ops : ℕ) (S : Type) := Fin ops × Word → StateT S PMF Word
def liftState (f : Z → S) (r : Word × Z) := (r.1,f r.2)

structure Coupling (K : ℕ) (P : Host ops S) (Q : Host ops T)
    (s : Z → S) (t : Z → T) (Inv : ℕ → Z → Prop) where
  weaken : ∀ n z,Inv (n+1) z → Inv n z
  transition : ∀ n z q, Inv (n+1) z → q.2.length ≤ K →
    ∃ d : PMF (Word × Z), P q (s z)=d.map (liftState s) ∧ Q q (t z)=d.map (liftState t) ∧
      ∀ r∈d.support,Inv n r.2

private theorem replay (A : Machine ops) (x : Word) (P : Host ops S) (Q : Host ops T)
    (s : Z → S) (t : Z → T) (Inv : ℕ → Z → Prop) (K : ℕ) (law : Coupling K P Q s t Inv)
    (f : Word → S → PMF Y) (g : Word → T → PMF Y)
    (done : ∀ n z w, Inv n z → w.length≤K → f w (s z)=g w (t z))
    (n : ℕ) (c : Config A.tapes Bool (Fin A.states) (Fin ops) x) (z : Z)
    (h : Inv n z) (out : c.tapes.output.length+n≤K)
    (buf : ∀ i,(c.channels i).queryBuffer.length+n≤K) :
    ((ProbOracleComp.runWith P (A.machine.runOracleConfigFrom n c) (s z)).bind fun r => f r.1.tapes.output r.2) =
    ((ProbOracleComp.runWith Q (A.machine.runOracleConfigFrom n c) (t z)).bind fun r => g r.1.tapes.output r.2) := by
  induction n generalizing c z with
  | zero =>
    simpa [MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom] using done 0 z _ h out
  | succ n ih =>
    cases state : c.tapes.state with
    | none =>
      simpa [MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,state] using done _ z _ h (by omega : c.tapes.output.length≤K)
    | some j =>
      simp only [MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,
        state,bind_map_left,ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.bind_bind]
      apply congrArg (PMF.bind _);funext b
      try dsimp only
      cases a : A.machine.tr j c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
      | step action symbol move =>
        apply ih _ z (law.weaken _ _ h)
        · simp only [Config.step,Turing.Action.apply,List.length_append]
          have := action.output.length_toList_le;omega
        · intro i;simp only [Config.step,List.length_append]
          have := (symbol i).length_toList_le;have := buf i;omega
      | query o next =>
        obtain ⟨d,hp,hq,rest⟩ := law.transition n z (o,(c.channels o).queryBuffer) h (by have := buf o;dsimp;omega)
        simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.bind_bind,hp,hq,PMF.bind_map,Function.comp_apply]
        apply Probability.PMF.bind_congr_on_support
        intro r hr
        apply ih _ r.2 (rest r hr)
        · change c.tapes.output.length+n≤K;omega
        · intro i
          by_cases eq : i=o
          · subst i;simp [Config.receive];omega
          · simpa [Config.receive,eq] using (show (c.channels i).queryBuffer.length+n≤K by have := buf i;omega)

theorem session (A : Machine ops) (x : Word) (P : Host ops S) (Q : Host ops T)
    (s : Z → S) (t : Z → T) (Inv : ℕ → Z → Prop) (K : ℕ) (law : Coupling K P Q s t Inv)
    (f : Word → S → PMF Y) (g : Word → T → PMF Y)
    (done : ∀ n z w, Inv n z → w.length≤K → f w (s z)=g w (t z))
    (z : Z) (start : Inv A.time z) (clock : A.time≤K) :
    ((A.runWith P x (s z)).bind (fun r => f r.1 r.2)) =
    ((A.runWith Q x (t z)).bind (fun r => g r.1 r.2)) := by
  simp only [Machine.runWith,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,PMF.bind_map]
  apply replay A x P Q s t Inv K law f g done A.time _ z start
  · simpa [MultiTapeMachine.initialConfig] using clock
  · intro i;simpa [MultiTapeMachine.initialConfig] using clock

end Foundations.ROMReachableReplay
