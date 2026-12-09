import Definitions.Def_Foundations_FDHAdaptiveGuess

/-! # Joint trace of all possible FDH challenge positions
A fresh public request records its message, and every other submitted
request records a blank. Private coin instructions do not advance the
trace. One trace simultaneously witnesses every adaptive pivot. -/
namespace Foundations.FDHAdaptiveSlotTrace
open SigabaNeo Cslib ROM FDHROM FDHAdaptivePivot FDHAdaptiveGuess
abbrev Row (α : Type) := List (Option Word) × α × State
noncomputable def trace {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) :
    Client α → State → PMF (Row α)
  | .pure z,s => PMF.pure ([],z,s)
  | .liftBind (.inl b) k,s => (ProbComp.unifOracle b).bind fun z => trace h allowed f (k z) s
  | .liftBind (.inr q) k,s => (simulated h allowed f q s).bind fun z =>
      (trace h allowed f (k z.1) z.2).map (fun r => ((if usable h q s then some q.2 else none)::r.1,r.2))

theorem forget {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : Client α) (s : State) :
    (trace h allowed f C s).map Prod.snd=ProbOracleComp.runWith (simulated h allowed f) C s := by
  induction C generalizing s with
  | pure a => simp [trace,ProbOracleComp.runWith_pure]
  | liftBind q k ih =>
    cases q with
    | inl b =>
      change _=((ProbComp.unifOracle b).map (fun z => (z,s))).bind _
      simp [trace,PMF.map_bind,PMF.bind_map,Function.comp_def,ih]
      rfl
    | inr q =>
      change _=(simulated h allowed f q s).bind _
      simp [trace,PMF.map_bind,PMF.map_comp,Function.comp_def,ih]
      rfl

noncomputable def score {α : Type} (accept : Word → α → Bool) (j : ℕ) (r : Row α) : Bool :=
  ((r.1[j]?.join).map fun m => unsignedScore m (accept m) r.2).getD false

theorem index {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : Client α) (s : State) (accept : Word → α → Bool) (j : ℕ) :
    (trace h allowed f C s).map (score accept j)=atSlot h allowed f accept none C j s := by
  induction C generalizing s j with
  | pure a => simp [trace,score,atSlot]
  | liftBind q k ih =>
    cases q with
    | inl b => simp [trace,atSlot,PMF.map_bind,ih]
    | inr q =>
      cases j with
      | succ j =>
        simp only [trace,PMF.map_bind,PMF.map_comp,atSlot]
        apply congrArg (PMF.bind _)
        funext z
        exact ih z.1 z.2 j
      | zero =>
        by_cases ok : usable h q s
        · simp only [trace,PMF.map_bind,PMF.map_comp,atSlot,if_pos ok]
          apply congrArg (PMF.bind _)
          funext z
          rw [←forget h allowed f (k z.1) z.2,PMF.map_comp]
          rfl
        · simp [trace,PMF.map_bind,PMF.map_comp,atSlot,ok,Function.comp_def,score]
          have drop (a : Word × State) : (trace h allowed f (k a.1) a.2).map (fun _ => false)=PMF.pure false :=
            PMF.map_const .. 
          simp_rw [drop];exact PMF.bind_const ..

theorem planting {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : Client α) (s : State) (accept : Word → α → Bool) (j : ℕ) :
    (trace h allowed f C s).map (score accept j)=
      (uniformWord h.outLen).bind fun x => atSlot h allowed f accept (some (f x)) C j s := by
  rw [index,exchange]
end Foundations.FDHAdaptiveSlotTrace
