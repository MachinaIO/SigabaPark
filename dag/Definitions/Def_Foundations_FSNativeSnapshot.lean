import Definitions.Def_Foundations_FSSavedRun
import Definitions.Def_Foundations_StopSim

/-! # Native configuration behind a saved Fiat–Shamir hash prefix
A paused machine stores the native multitape configuration, pending channel,
destination state and remaining clock. Supplying a reply performs the original
receive transition and resumes at that clock. An arbitrary final verifier
computation can be appended after adversary termination. -/
namespace Foundations.FSNativeSnapshot
open Cslib SigabaNeo Turing MultiTapeMachine MultiTapePTM FSSavedRun StopSim ROM
variable {σ α Q : Type}

private theorem sampled (O : Q → StateT σ PMF Word) {β : Type} (D : ProbComp β)
    (f : β → Split.Prog Q Word α) (s : σ) (j : ℕ) :
    pause O (ProbOracleComp.sample D >>= f) s j = (ProbComp.eval D).bind (fun a => pause O (f a) s j) := by
  induction D using PFunctor.FreeM.induction with
  | pure a => simp [ProbComp.eval]
  | lift_bind n k ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    change (ProbComp.unifOracle n).bind _ = _
    rw [show ProbComp.eval (PFunctor.FreeM.liftBind (P:=⟨ℕ,unifSpec⟩) n k) = (ProbComp.unifOracle n).bind (fun i => ProbComp.eval (k i)) from rfl,PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext ih)

structure Snapshot (k ops : ℕ) (S σ : Type) (input : Word) where
  config : Config k Bool S (Fin ops) input
  port : Fin ops
  next : S
  clock : ℕ
  store : σ

variable {k ops : ℕ} {S : Type} {input : Word}
abbrev Query (ops : ℕ) := Fin ops × Word
abbrev Native (k ops : ℕ) (S σ α : Type) (input : Word) :=
  Cut (Query ops) σ α ⊕ Snapshot k ops S σ input

variable (M : MultiTapePTM k Bool S (Fin ops)) (O : Query ops → StateT σ PMF Word)
    (finish : Word → Split.Prog (Query ops) Word α)

noncomputable def decode : Native k ops S σ α input → Cut (Query ops) σ α
  | .inl z => z
  | .inr snap => .inr ((snap.port,(snap.config.channels snap.port).queryBuffer),snap.store,
      fun r => progC M snap.clock (snap.config.receive snap.port snap.next r) >>= finish)

noncomputable def save : ℕ → Config k Bool S (Fin ops) input → σ → ℕ → PMF (Native k ops S σ α input)
  | 0,c,s,j => (pause O (finish c.tapes.output) s j).map Sum.inl
  | n+1,c,s,j => match c.tapes.state with
    | none => (pause O (finish c.tapes.output) s j).map Sum.inl
    | some a => (ProbComp.eval (ProbComp.uniform Bool)).bind fun bit =>
      match M.tr a c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | .step ac sy mv => save n (c.step ac sy mv) s j
      | .query o next => match j with
        | 0 => PMF.pure (.inr ⟨c,o,next,n,s⟩)
        | j+1 => (O (o,(c.channels o).queryBuffer) s).bind (fun r => save n (c.receive o next r.1) r.2 j)

theorem law (n : ℕ) (c : Config k Bool S (Fin ops) input) (s : σ) (j : ℕ) :
    (save M O finish n c s j).map (decode M finish) = pause O (progC M n c >>= finish) s j := by
  have final (a : Word) (st : σ) (i : ℕ) :
      ((pause O (finish a) st i).map (Sum.inl (β:=Snapshot k ops S σ input))).map (decode M finish)=
        pause O (finish a) st i := by rw [PMF.map_comp];exact PMF.map_id _
  induction n generalizing c s j with
  | zero => rw [save,progC_zero,pure_bind,final]
  | succ n ih =>
    cases hs : c.tapes.state with
    | none => rw [save,hs,progC_halted M _ _ hs,pure_bind,final]
    | some a =>
      rw [save,hs,progC_succ M n c a hs,bind_assoc,sampled,PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext bit
      unfold progAfter stepO
      cases ht : M.tr a c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step ac sy mv => exact ih _ s j
      | query o next =>
        simp only [bind_assoc]
        cases j with
        | zero => rw [PMF.pure_map];rfl
        | succ j => rw [PMF.map_bind];exact congrArg (PMF.bind _) (funext fun r => ih _ r.2 j)

theorem initial (A : Machine ops) (O : Query ops → StateT σ PMF Word)
    (finish : Word → Split.Prog (Query ops) Word α) (x : Word) (s : σ) (j : ℕ) :
    (save A.machine O finish A.time (A.machine.initialConfig x) s j).map (decode A.machine finish) =
    pause O (A.machine.runOracle A.time x >>= finish) s j := by
  exact law ..
end Foundations.FSNativeSnapshot
