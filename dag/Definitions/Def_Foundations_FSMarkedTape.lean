import Definitions.Def_Foundations_StopSim
import Definitions.Def_Foundations_ThresholdOracleClock

/-! # Clocked native checkpoint tape for a Fiat–Shamir reduction
The tape marks the transition immediately before the chosen external call.
It retains the transition's private coin, all tapes, and the channel buffers.
Each source instruction takes two transitions. Ordinary calls and the selected
call receive their actual replies without changing the source distribution. -/
namespace Foundations.FSMarkedTape
open Cslib SigabaNeo Turing MultiTapeMachine MultiTapePTM StopSim
variable {k ops : ℕ} {S σ : Type} {x : List Bool}
abbrev St (j : ℕ) (S : Type) := Fin (j+2) × Option (Bool × Bool) × S
def live {j : ℕ} (r : Fin (j+2)) (q : S) : St j S := (r,none,q)
def pending {j : ℕ} (r : Fin (j+2)) (bit mark : Bool) (q : S) : St j S := (r,some (bit,mark),q)
def marked {j : ℕ} : St j S → Bool := fun s => (s.2.1.map Prod.snd).getD false
def down {j : ℕ} (r : Fin (j+2)) : Fin (j+2) := ⟨r.val-1,by have := r.isLt;omega⟩

def flag {j} (r : Fin (j+2)) (tr : MultiTapeMachine.Action k Bool S (Fin ops)) : Bool :=
  match tr with
  | .query _ _ => decide (r.val=1)
  | .step _ _ _ => false

def idle {j : ℕ} (q : St j S) : Turing.Action k Bool (St j S) := ⟨0,fun _ => (none,0),none,some q⟩

def tape (j : ℕ) (M : MultiTapePTM k Bool S (Fin ops)) : MultiTapePTM k Bool (St j S) (Fin ops) where
  initial := live ⟨j+1,by omega⟩ M.initial
  tr s inp work ans coin := match s.2.1 with
    | none =>
      let m := flag s.1 (M.tr s.2.2 inp work ans coin)
      .step (idle (pending s.1 coin m s.2.2)) (fun _ => none) (fun _ => 0)
    | some (bit,_) => match M.tr s.2.2 inp work ans bit with
      | .step a sy mv => .step {a with state:=a.state.map (live s.1)} sy mv
      | .query o n => .query o (live (down s.1) n)

theorem marker {j : ℕ} (r : Fin (j+2)) (q : S) (bit : Bool)
    (ins : MultiTapeMachine.Action k Bool S (Fin ops)) :
    marked (pending r bit (flag r ins) q)=true ↔ r.val=1 ∧ ∃ o n, ins=.query o n := by
  cases ins <;> simp [flag,marked,pending]

private theorem idle_step {j : ℕ} (r : Fin (j+2)) (c : Config k Bool S (Fin ops) x) (q : S)
    (hs : c.tapes.state=some q) (bit m : Bool) :
    (c.mapState (live r)).step (idle (pending r bit m q)) (fun _ => none) (fun _ => 0) =
    c.mapState (pending r bit m) := by
  refine Config.ext (Cfg.ext ?_ ?_ ?_ ?_ ?_) ?_
  · simp [Config.step,Config.mapState,Cfg.mapState,idle,Turing.Action.apply,hs]
  · exact moveInputPos_zero _
  · funext i z; simp [Config.step,Config.mapState,Cfg.mapState,idle,Turing.Action.apply]
  · funext i; simp [Config.step,Config.mapState,Cfg.mapState,idle,Turing.Action.apply]
  · simp [Config.step,Config.mapState,Cfg.mapState,idle,Turing.Action.apply]
  · funext o;cases hh : c.channels o; simp [Config.step,Config.mapState,hh]

theorem simulate (j : ℕ) (M : MultiTapePTM k Bool S (Fin ops)) (O : Fin ops × List Bool → StateT σ PMF (List Bool))
    (n : ℕ) (r : Fin (j+2)) (c : Config k Bool S (Fin ops) x) (s : σ) :
    ProbOracleComp.runWith O (progC (tape j M) (2*n) (c.mapState (live r))) s =
    ProbOracleComp.runWith O (progC M n c) s := by
  induction n generalizing r c s with
  | zero => simp only [Nat.mul_zero,progC_zero,ProbOracleComp.runWith_pure,Config.mapState_tapes_output]
  | succ n ih =>
    cases hs : c.tapes.state with
    | none =>
      rw [progC_halted _ _ _ (by simp [hs]),progC_halted _ _ _ hs]
      rfl
    | some q =>
      rw [show 2*(n+1)=(2*n+1)+1 by omega,runWith_progC_succ O _ _ _ (live r q) (by simp [hs]),
        runWith_progC_succ O _ _ _ q hs]
      apply congrArg (PMF.bind _)
      funext bit
      let ins := M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit
      let m := flag r ins
      change ProbOracleComp.runWith O (progC (tape j M) (2*n+1)
        ((c.mapState (live r)).step (idle (pending r bit m q)) _ _)) s = _
      rw [idle_step r c q hs bit m,runWith_progC_succ O _ _ _ (pending r bit m q) (by simp [hs])]
      unfold runAfter stepO
      cases ht : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step a sy mv =>
        have ht' (b : Bool) : (tape j M).tr (pending r bit m q) (c.mapState (pending r bit m)).tapes.inputSymbol
            (c.mapState (pending r bit m)).tapes.workTapeSymbols (c.mapState (pending r bit m)).answerSymbols b =
            .step {a with state:=a.state.map (live r)} sy mv := by
          simp only [tape,pending]
          change (match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
            | .step ac sy mv => MultiTapeMachine.Action.step {ac with state:=ac.state.map (live r)} sy mv
            | .query o next => MultiTapeMachine.Action.query o (live (down r) next))=_
          rw [ht]
        simp only [ht',PMF.bind_const]
        exact ih r (c.step a sy mv) s
      | query o next =>
        have ht' (b : Bool) : (tape j M).tr (pending r bit m q) (c.mapState (pending r bit m)).tapes.inputSymbol
            (c.mapState (pending r bit m)).tapes.workTapeSymbols (c.mapState (pending r bit m)).answerSymbols b =
            .query o (live (down r) next) := by
          simp only [tape,pending]
          change (match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
            | .step ac sy mv => MultiTapeMachine.Action.step {ac with state:=ac.state.map (live r)} sy mv
            | .query o next => MultiTapeMachine.Action.query o (live (down r) next))=_
          rw [ht]
        simp only [ht',PMF.bind_const]
        exact congrArg (PMF.bind _) (funext fun w => ih (down r) (c.receive o next w.1) w.2)

noncomputable def machine (j : ℕ) (A : Machine ops) := Machine.ofPTMOps (tape j A.machine) (2*A.time)

theorem law (j : ℕ) (A : Machine ops) (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ) :
    (machine j A).runWith O x s=A.runWith O x s := by
  rw [machine,Machine.runWith_ofPTMOps]
  exact simulate j A.machine O A.time ⟨j+1,by omega⟩ (A.machine.initialConfig x) s

theorem cost (j : ℕ) (A : Machine ops) : (machine j A).cost ≤ 100*(j+2)^2*A.cost := by
  let t := 5*(j+2)
  have card : Fintype.card (St j (Fin A.states))=A.states*t := by simp [St,t];ring
  have sz : Nat.size (A.states*t) ≤ Nat.size A.states + t :=
    (SigabaNeo.size_mul_le' ..).trans (Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) _)
  have he : Machine.entryBits A.tapes (A.states*t) ops ≤ (t+1)*Machine.entryBits A.tapes A.states ops := by
    unfold Machine.entryBits at *; nlinarith
  have hd : (machine j A).descLen ≤ t*(t+1)*A.descLen := by
    rw [machine,Machine.descLen_ofPTMOps,card]
    calc 6*(A.states*t)*3^A.tapes*3^ops*Machine.entryBits A.tapes (A.states*t) ops ≤
          6*(A.states*t)*3^A.tapes*3^ops*((t+1)*Machine.entryBits A.tapes A.states ops) := Nat.mul_le_mul_left _ he
         _ = _ := by unfold Machine.descLen;ring
  have hmul : t*(t+1) ≤ 100*(j+2)^2 := by unfold t;nlinarith
  have units : 2 ≤ 100*(j+2)^2 := by
    have h : 0<(j+2)^2 := by positivity
    omega
  change 2*A.time+(machine j A).descLen≤_
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ units) (hd.trans (Nat.mul_le_mul_right _ hmul))).trans_eq (Nat.mul_add ..).symm
end Foundations.FSMarkedTape
