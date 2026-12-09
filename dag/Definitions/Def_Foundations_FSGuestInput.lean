import Definitions.Def_Foundations_FSPhaseDispatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-! # Hardwiring the guest input of a ROM reduction
The guest's read-only input head is stored in finite control. This permits
a one-port challenger to provide its prescribed parameter word while the
guest sees the original NIZK parameter word and receives all actual answers.
The clock is preserved and the extra description cost is quadratic in the word length. -/
namespace Foundations.FSGuestInput
open Cslib SigabaNeo Turing MultiTapeMachine MultiTapePTM StopSim
abbrev Word := List Bool
abbrev St (x : Word) (S : Type) := Fin (x.length+2) × S
variable {k ops : ℕ} {S σ : Type}
def tape (x : Word) (M : MultiTapePTM k Bool S (Fin ops)) : MultiTapePTM k Bool (St x S) (Fin ops) where
  initial := (1,M.initial)
  tr s _ work ans coin := match M.tr s.2 (inputAt x s.1.val) work ans coin with
    | .query o q => .query o (s.1,q)
    | .step a sy mv => .step {a with inputTape:=0,state:=a.state.map (Prod.mk (moveInputPos s.1 a.inputTape))} sy mv

def embed {x : Word} (actual : Word) (c : Config k Bool S (Fin ops) x) : Config k Bool (St x S) (Fin ops) actual :=
  ⟨⟨c.tapes.state.map (Prod.mk c.tapes.inputPos),1,c.tapes.workTapes,c.tapes.workTapePos,c.tapes.output⟩,c.channels⟩

private theorem step {x : Word} (actual : Word) (c : Config k Bool S (Fin ops) x)
    (a : Turing.Action k Bool S) (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    (embed actual c).step {a with inputTape:=0,state:=a.state.map (Prod.mk (moveInputPos c.tapes.inputPos a.inputTape))} sy mv =
      embed actual (c.step a sy mv) := by
  refine Config.ext (Cfg.ext rfl ?_ rfl rfl rfl) rfl
  exact moveInputPos_zero (1 : Fin (actual.length+2))

theorem sim (x actual : Word) (M : MultiTapePTM k Bool S (Fin ops)) (O : Fin ops × Word → StateT σ PMF Word)
    (n : ℕ) (c : Config k Bool S (Fin ops) x) (s : σ) :
    ProbOracleComp.runWith O (progC (tape x M) n (embed actual c)) s=ProbOracleComp.runWith O (progC M n c) s := by
  induction n generalizing c s with
  | zero => simp only [progC_zero,ProbOracleComp.runWith_pure];rfl
  | succ n ih =>
    cases hs : c.tapes.state with
    | none =>
      rw [progC_halted _ _ _ (by simp [embed,hs]),progC_halted _ _ _ hs];rfl
    | some q =>
      rw [runWith_progC_succ O _ _ _ (c.tapes.inputPos,q) (by simp [embed,hs]),runWith_progC_succ O _ _ _ q hs]
      apply congrArg (PMF.bind _);funext bit
      unfold runAfter stepO
      have tr : (tape x M).tr (c.tapes.inputPos,q) (embed actual c).tapes.inputSymbol
          (embed actual c).tapes.workTapeSymbols (embed actual c).answerSymbols bit =
        match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
        | .query o a => .query o (c.tapes.inputPos,a)
        | .step a sy mv => .step {a with inputTape:=0,state:=a.state.map (Prod.mk (moveInputPos c.tapes.inputPos a.inputTape))} sy mv := by
        simp only [Cfg.inputSymbol_eq_inputAt];rfl
      rw [tr]
      cases ht : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step a sy mv => exact (congrArg (fun cc => ProbOracleComp.runWith O (progC (tape x M) n cc) s) (step actual c a sy mv)).trans (ih _ _)
      | query o a => exact congrArg (PMF.bind _) (funext fun v => ih (c.receive o a v.1) v.2)

noncomputable def machine (x : Word) (A : Machine ops) := Machine.ofPTMOps (tape x A.machine) A.time

theorem law (x actual : Word) (A : Machine ops) (O : Fin ops × Word → StateT σ PMF Word) (s : σ) :
    (machine x A).runWith O actual s=A.runWith O x s := by
  rw [machine,Machine.runWith_ofPTMOps]
  exact sim x actual A.machine O A.time (A.machine.initialConfig x) s

theorem cost (x : Word) (A : Machine ops) : (machine x A).cost≤(x.length+2)*(x.length+3)*A.cost := by
  let t := x.length+2
  have cd : Fintype.card (St x (Fin A.states))=A.states*t := by simp [St,t,Nat.mul_comm]
  have sz : Nat.size (A.states*t)≤Nat.size A.states+t :=
    (SigabaNeo.size_mul_le' ..).trans (Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) _)
  have et : Machine.entryBits A.tapes (A.states*t) ops≤(t+1)*Machine.entryBits A.tapes A.states ops := by
    unfold Machine.entryBits;nlinarith
  have de : (machine x A).descLen ≤ t*(t+1)*A.descLen := by
    rw [machine,Machine.descLen_ofPTMOps,cd]
    calc _ ≤ 6*(A.states*t)*3^A.tapes*3^ops*((t+1)*Machine.entryBits A.tapes A.states ops) := Nat.mul_le_mul_left _ et
         _ = _ := by unfold Machine.descLen;ring
  have ht : 1≤t*(t+1) := by dsimp [t];nlinarith
  change A.time+(machine x A).descLen≤t*(t+1)*(A.time+A.descLen)
  rw [Nat.mul_add];exact Nat.add_le_add (by simpa using Nat.mul_le_mul_right A.time ht) de
end Foundations.FSGuestInput
