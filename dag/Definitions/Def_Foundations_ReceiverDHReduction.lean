import Definitions.Def_Foundations_DHSigncryptionROM
import SigabaNeoStd.Machines.Inline.Routine

/-! # From receiver-only interactive DH to double-interactive DH

Boneh–Shoup Theorems 13.10 and 13.11. Embed the receiver-side decision oracle on
channel one of the two-channel challenge. The transformed tape machine retains
the input, random coins, work tapes, control states and clock. This gives a
constant description-cost loss independent of group parameters. -/
namespace Foundations.ReceiverDHReduction
open SigabaNeo Cslib Turing DHSigncryptionROM ROM

section Relabel

variable {k ops : ℕ}

/-- Data on `ops + 1` channels from data on the final `ops` and a value for channel zero. -/
def liftL {α : Type} (d : α) (f : Fin ops → α) : Fin (ops + 1) → α := Fin.cons d f

@[simp] theorem lift_zero {α : Type} (d : α) (f : Fin ops → α) : liftL d f (0) = d :=
  rfl

@[simp] theorem lift_succ {α : Type} (d : α) (f : Fin ops → α) (o : Fin ops) :
    liftL d f o.succ = f o :=
  rfl

/-- An instruction with its successor state embedded and its channels the final `ops` ones. -/
def relab {S S' : Type} (emb : S → S') :
    MultiTapeMachine.Action k Bool S (Fin ops) → MultiTapeMachine.Action k Bool S' (Fin (ops + 1))
  | .step a sy mv => .step { a with state := a.state.map emb } (liftL none sy) (liftL 0 mv)
  | .query o nx => .query o.succ (emb nx)

/-- A configuration with its state embedded, its channels the final `ops` ones, and the first
channel in the state `chL`. -/
def embC {S S' : Type} {x : List Bool} (emb : S → S') (chL : MultiTapeMachine.Channel Bool)
    (c : MultiTapeMachine.Config k Bool S (Fin ops) x) :
    MultiTapeMachine.Config k Bool S' (Fin (ops + 1)) x :=
  ⟨c.tapes.mapState (Option.map emb), liftL chL c.channels⟩

variable {S S' : Type} {x : List Bool} (emb : S → S') (chL : MultiTapeMachine.Channel Bool)

theorem embC_step (c : MultiTapeMachine.Config k Bool S (Fin ops) x) (a : Turing.Action k Bool S)
    (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    (embC emb chL c).step { a with state := a.state.map emb } (liftL none sy) (liftL 0 mv) =
      embC emb chL (c.step a sy mv) := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · rfl
  · funext o
    refine Fin.cases ?_ (fun o => ?_) o
    · simp [embC, MultiTapeMachine.Config.step]
    · simp [embC, MultiTapeMachine.Config.step]

theorem embC_receive (c : MultiTapeMachine.Config k Bool S (Fin ops) x) (o : Fin ops) (nx : S)
    (ans : List Bool) :
    (embC emb chL c).receive o.succ (emb nx) ans = embC emb chL (c.receive o nx ans) := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · rfl
  · funext o'
    refine Fin.cases ?_ (fun o' => ?_) o'
    · have : 0 ≠ o.succ := (Fin.succ_ne_zero o).symm
      simp [embC, MultiTapeMachine.Config.receive, Function.update_of_ne this]
    · by_cases h : o' = o
      · subst h; simp [embC, MultiTapeMachine.Config.receive]
      · have h' : o'.succ ≠ o.succ := fun e => h (Fin.succ_injective _ e)
        simp [embC, MultiTapeMachine.Config.receive, Function.update_of_ne h,
          Function.update_of_ne h']

/-- **Relabelled machines run as the original one** against the restricted oracle, the extra
channel left alone. -/
theorem lawA_relab {σ : Type} (M : MultiTapePTM k Bool S (Fin ops))
    (M' : MultiTapePTM k Bool S' (Fin (ops + 1)))
    (htr : ∀ q inp work ans bit, M'.tr (emb q) inp work ans bit =
      relab emb (M.tr q inp work (fun o => ans o.succ) bit))
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) :
    ∀ (n : ℕ) (c : MultiTapeMachine.Config k Bool S (Fin ops) x) (s : σ),
      ProbOracleComp.runWith O (M'.runOracleConfigFrom n (embC emb chL c)) s =
        (ProbOracleComp.runWith (fun q => O (q.1.succ, q.2)) (M.runOracleConfigFrom n c) s).map
          (fun r => (embC emb chL r.1, r.2)) := by
  intro n
  induction n with
  | zero =>
    intro c s
    rw [law_zero, law_zero, PMF.pure_map]
  | succ n ih =>
    intro c s
    cases hc : c.tapes.state with
    | none =>
      have hc' : (embC emb chL c).tapes.state = none := by simp [embC, hc, Cfg.mapState]
      rw [law_halted _ _ _ _ _ hc', law_halted _ _ _ _ _ hc, PMF.pure_map]
    | some q =>
      have hc' : (embC emb chL c).tapes.state = some (emb q) := by
        simp [embC, hc, Cfg.mapState]
      rw [law_succ_live _ _ _ _ _ hc', law_succ_live _ _ _ _ _ hc, PMF.map_bind]
      congr 1
      funext bit
      have hin : (embC emb chL c).tapes.inputSymbol = c.tapes.inputSymbol := rfl
      have hwk : (embC emb chL c).tapes.workTapeSymbols = c.tapes.workTapeSymbols := rfl
      have hans : (fun o : Fin ops => (embC emb chL c).answerSymbols o.succ) =
          c.answerSymbols := by
        funext o
        simp [embC, MultiTapeMachine.Config.answerSymbols]
      rw [htr, hin, hwk, hans]
      cases M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step a sy mv =>
        simp only [relab, stepLaw]
        rw [embC_step, ih]
      | query o nx =>
        simp only [relab, stepLaw]
        have hb : ((embC emb chL c).channels o.succ).queryBuffer =
            (c.channels o).queryBuffer := by simp [embC]
        rw [hb, PMF.map_bind]
        congr 1
        funext r
        rw [embC_receive, ih]

end Relabel

def tape {k n : ℕ} {S : Type} (M : MultiTapePTM k Bool S (Fin n)) :
    MultiTapePTM k Bool S (Fin (n+1)) where
  initial := M.initial
  tr q inp work ans bit := relab id (M.tr q inp work (fun o => ans o.succ) bit)

def machine {n : ℕ} (A : Machine n) : Machine (n+1) :=
  ⟨A.tapes,A.states,tape A.machine,A.time⟩

theorem machine_law {n : ℕ} {σ : Type} (A : Machine n)
    (O : Fin (n+1) × Word → StateT σ PMF Word) (input : Word) (s : σ) :
    (machine A).runWith O input s = A.runWith (fun q => O (q.1.succ,q.2)) input s := by
  let c := A.machine.initialConfig input
  let blank : MultiTapeMachine.Channel Bool := ⟨[],[],0⟩
  have ini : (tape A.machine).initialConfig input = embC id blank c := by
    apply MultiTapeMachine.Config.ext
    · rfl
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [embC,blank,c,MultiTapeMachine.initialConfig]
  have sim := lawA_relab id blank A.machine (tape A.machine) (by intros; rfl) O A.time c s
  unfold Machine.runWith
  simp only [machine,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,ini,sim,PMF.map_comp]
  rfl

theorem cost (A : Machine 1) : (machine A).cost ≤ 5*A.cost := by
  let D := 6*A.states*3^A.tapes
  change A.time + D*9*(4+4*A.tapes+8+2+Nat.size A.states) ≤
    5*(A.time+D*3*(4+4*A.tapes+4+1+Nat.size A.states))
  dsimp [D]
  nlinarith [Nat.zero_le (A.states * 3^A.tapes),Nat.zero_le (A.states * 3^A.tapes * A.tapes),
    Nat.zero_le (A.states * 3^A.tapes * Nat.size A.states)]

end Foundations.ReceiverDHReduction
