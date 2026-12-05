import Definitions.Def_Foundations_FSPhaseDispatch
import Definitions.Def_Foundations_FSIndexTape

/-! # One native tape for the uniform Fiat–Shamir pivot
A single transition table reads k private coins before entering one of the
fixed-pivot dispatchers. It runs the guest on its unchanged input, with fresh
independent coins and the original oracle state. Clocks include the sampling
phase even when k is zero. -/
namespace Foundations.FSRandomDispatch
open Cslib SigabaNeo Turing MultiTapeMachine MultiTapePTM StopSim FSPhaseDispatch
abbrev I (k : ℕ) := Fin (2^k)
abbrev State (k : ℕ) (S : Type) := (Fin (k+1) × I k) ⊕ (Σ i : I k, St i.val S)
def entry {k : ℕ} {S : Type} (i : I k) (q : St i.val S) : State k S := .inr ⟨i,q⟩
def digit {k : ℕ} (a : I k) (b : Bool) : I k := ⟨(2*a.val+b.toNat)%2^k,Nat.mod_lt _ (by positivity)⟩

variable {m ops : ℕ} {S σ : Type} {x : W}
def tape (k : ℕ) (port : Fin ops) (M : MultiTapePTM m Bool S (Fin ops)) : MultiTapePTM m Bool (State k S) (Fin ops) where
  initial := .inl (⟨k,by omega⟩,⟨0,by positivity⟩)
  tr s inp work ans bit := match s with
    | .inr ⟨i,q⟩ => ((FSPhaseDispatch.tape i port M).tr q inp work ans bit).mapState (entry i)
    | .inl (t,a) =>
      let q : State k S := if t.val=0 then entry a (FSPhaseDispatch.tape a port M).initial
        else .inl (⟨t.val-1,by have := t.isLt;omega⟩,digit a bit)
      .step ⟨0,fun _ => (none,0),none,some q⟩ (fun _ => none) (fun _ => 0)

private theorem branch (k : ℕ) (port : Fin ops) (M : MultiTapePTM m Bool S (Fin ops))
    (i : I k) (O : Fin ops × W → StateT σ PMF W) (n : ℕ) (c : Config m Bool (St i.val S) (Fin ops) x) (s : σ) :
    ProbOracleComp.runWith O (progC (tape k port M) n (c.mapState (entry i))) s =
      ProbOracleComp.runWith O (progC (FSPhaseDispatch.tape i port M) n c) s := by
  induction n generalizing c s with
  | zero => simp [progC_zero]
  | succ n ih =>
    cases hs : c.tapes.state with
    | none => rw [progC_halted _ _ _ (by simp [hs]),progC_halted _ _ _ hs];rfl
    | some q =>
      rw [runWith_progC_succ O _ _ _ (entry i q) (by simp [hs]),runWith_progC_succ O _ _ _ q hs]
      apply congrArg (PMF.bind _);funext b
      unfold runAfter stepO
      have tr : (tape k port M).tr (entry i q) (c.mapState (entry i)).tapes.inputSymbol
          (c.mapState (entry i)).tapes.workTapeSymbols (c.mapState (entry i)).answerSymbols b =
          ((FSPhaseDispatch.tape i port M).tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b).mapState (entry i) := rfl
      rw [tr]
      cases e : (FSPhaseDispatch.tape i port M).tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
      | step a sy mv => exact ih (c.step a sy mv) s
      | query o nx => exact congrArg (PMF.bind _) (funext fun r => ih (c.receive o nx r.1) r.2)

def blank (k : ℕ) (M : MultiTapePTM m Bool S (Fin ops)) (w : W) (q : State k S) :
    Config m Bool (State k S) (Fin ops) w := (M.initialConfig w).mapState (fun _ => q)

private theorem stay (k : ℕ) (M : MultiTapePTM m Bool S (Fin ops)) (w : W) (q t : State k S) :
    (blank k M w q).step ⟨0,fun _ => (none,0),none,some t⟩ (fun _ => none) (fun _ => 0)=blank k M w t := by
  refine Config.ext (Cfg.ext ?_ ?_ ?_ ?_ ?_) ?_
  · rfl
  · simp [blank,Config.step,Turing.Action.apply,Config.mapState,Cfg.mapState,moveInputPos_zero]
  · funext i z;simp [blank,Config.step,Turing.Action.apply,Config.mapState,Cfg.mapState]
  · funext i;simp [blank,Config.step,Turing.Action.apply,Config.mapState,Cfg.mapState]
  · simp [blank,Config.step,Turing.Action.apply,Config.mapState,Cfg.mapState]
  · funext o;apply Channel.ext <;> simp [blank,Config.step,Config.mapState]

theorem sample_run (k : ℕ) (port : Fin ops) (M : MultiTapePTM m Bool S (Fin ops))
    (O : Fin ops × W → StateT σ PMF W) (N : ℕ) (w : W) (s : σ)
    (n : ℕ) (hn : n<k+1) (a : I k) :
    ProbOracleComp.runWith O (progC (tape k port M) (N+1+n) (blank k M w (.inl (⟨n,hn⟩,a)))) s =
      (BitString.uniformList n).bind fun bits =>
        let i := bits.foldl digit a
        ProbOracleComp.runWith O ((FSPhaseDispatch.tape i port M).runOracle N w) s := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.add_zero,BitString.uniformList_zero,PMF.pure_bind,List.foldl_nil]
    rw [runWith_progC_succ O _ _ _ _ (show (blank k M w (.inl (⟨0,hn⟩,a))).tapes.state=some _ from rfl)]
    change ((Probability.PMF.uniformOfFintype Bool).bind fun _ => ProbOracleComp.runWith O
      (progC _ N ((blank k M w _).step ⟨0,fun _ => (none,0),none,some (entry a (FSPhaseDispatch.tape a port M).initial)⟩ _ _)) s)=_
    rw [PMF.bind_const,stay]
    exact branch k port M a O N ((FSPhaseDispatch.tape a port M).initialConfig w) s
  | succ n ih =>
    rw [show N+1+(n+1)=(N+1+n)+1 by omega,runWith_progC_succ O _ _ _ _ (show (blank k M w (.inl (⟨n+1,hn⟩,a))).tapes.state=some _ from rfl),
      BitString.uniformList_succ,PMF.bind_bind]
    apply congrArg (PMF.bind _);funext bit
    rw [PMF.bind_map]
    change ProbOracleComp.runWith O (progC _ (N+1+n) ((blank k M w _).step
      ⟨0,fun _ => (none,0),none,some (.inl (⟨n,by omega⟩,digit a bit))⟩ _ _)) s=_
    rw [stay];exact ih (by omega) _

noncomputable def machine (k : ℕ) (port : Fin ops) (A : Machine ops) :=
  Machine.ofPTMOps (tape k port A.machine) (3*A.time+1+k)

theorem value {k : ℕ} (bs : W) (a : I k) :
    (bs.foldl digit a).val=(bs.foldl (fun x b => 2*x+b.toNat) a.val)%2^k := by
  induction bs generalizing a with
  | nil => simp [Nat.mod_eq_of_lt a.isLt]
  | cons b l ih =>
    simp only [List.foldl_cons,ih]
    clear ih
    have congru (x y : ℕ) (eq : x ≡ y [MOD 2^k]) :
        l.foldl (fun x b => 2*x+b.toNat) x ≡ l.foldl (fun x b => 2*x+b.toNat) y [MOD 2^k] := by
      induction l generalizing x y with
      | nil => exact eq
      | cons c l hh => exact hh _ _ ((eq.mul_left 2).add_right c.toNat)
    exact congru _ _ (Nat.mod_modEq ..)

theorem law (k : ℕ) (port : Fin ops) (A : Machine ops) (O : Fin ops × W → StateT σ PMF W) (w : W) (s : σ) :
    (machine k port A).runWith O w s=(Probability.PMF.uniformOfFintype (I k)).bind fun i =>
      (FSPhaseDispatch.machine i port A).runWith O w s := by
  rw [machine,Machine.runWith_ofPTMOps]
  have eq := sample_run k port A.machine O (3*A.time) w s k (by omega) ⟨0,by positivity⟩
  rw [show (tape k port A.machine).runOracle (3*A.time+1+k) w =
    progC _ _ (blank k A.machine w (.inl (⟨k,by omega⟩,⟨0,by positivity⟩))) from rfl,eq]
  have bits := BitString.uniformList_binaryValue k
  let f := fun i : I k => (FSPhaseDispatch.machine i port A).runWith O w s
  have same := congrArg (fun D => PMF.bind D (fun n : ℕ => f ⟨n%2^k,Nat.mod_lt _ (by positivity)⟩)) bits
  simp only [PMF.bind_map,Function.comp_def] at same
  convert same using 1
  · apply congrArg (PMF.bind _);funext w
    have he : w.foldl digit (⟨0,by positivity⟩ : I k)=⟨BitString.binaryValue w%2^k,by apply Nat.mod_lt;positivity⟩ :=
      Fin.ext (value ..)
    rw [he];symm;exact Machine.runWith_ofPTMOps ..
  · apply congrArg (PMF.bind _);funext i
    exact congrArg f (show i=⟨i.val%2^k,Nat.mod_lt _ (by positivity)⟩ from Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)
end Foundations.FSRandomDispatch
