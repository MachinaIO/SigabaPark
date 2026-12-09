import Definitions.Def_Foundations_FDHAdaptivePivot

/-! # An adaptive FDH slot guess with an image-only signing simulator
The guess counts every adversarial port request and ignores private random
bits. At the guessed fresh public query it installs the supplied challenge
and runs the remaining client against the image-only oracle. A guessed
signing request, repeated hash or missing slot loses. -/
namespace Foundations.FDHAdaptiveGuess
open SigabaNeo Cslib ROM FDHROM FDHTargetEmbedding FDHAdaptivePivot
abbrev Client (α : Type) := ProbOracleComp (fun _ : Fin 2 × Word => Word) α

def usable (h : ROM.Params) (q : Fin 2 × Word) (s : State) : Prop :=
  q.1=1 ∧ q.2.length≤h.maxInput ∧ s.table.lookup q.2=none
instance (h : ROM.Params) (q : Fin 2 × Word) (s : State) : Decidable (usable h q s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

noncomputable def atSlot {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (accept : Word → α → Bool) (image : Option Word) : Client α → ℕ → State → PMF Bool
  | .pure _,_,_ => PMF.pure false
  | .liftBind (.inl b) k,j,s => (ProbComp.unifOracle b).bind fun z => atSlot h allowed f accept image (k z) j s
  | .liftBind (.inr q) k,j+1,s => (simulated h allowed f q s).bind fun z =>
    atSlot h allowed f accept image (k z.1) j z.2
  | .liftBind (.inr q) k,0,s =>
    if usable h q s then
      match image with
      | none => ((simulated h allowed f q s).bind fun z =>
          ProbOracleComp.runWith (simulated h allowed f) (k z.1) z.2).map (unsignedScore q.2 (accept q.2))
      | some y => (ProbOracleComp.runWith (handler h allowed f q.2 y []) (k y) (record true s q.2)).map
          (unsignedScore q.2 (accept q.2))
    else PMF.pure false

theorem exchange {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (accept : Word → α → Bool) (C : Client α) (j : ℕ) (s : State) :
    atSlot h allowed f accept none C j s =
      (uniformWord h.outLen).bind fun x => atSlot h allowed f accept (some (f x)) C j s := by
  induction C generalizing j s with
  | pure a => simp [atSlot,PMF.bind_const]
  | liftBind q k ih =>
    cases q with
    | inl b =>
      simp only [atSlot];conv_rhs => rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun z => ih z j s)
    | inr q =>
      cases j with
      | succ j =>
        simp only [atSlot];conv_rhs => rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun z => ih z.1 j z.2)
      | zero =>
        by_cases ok : usable h q s
        · obtain ⟨op,m⟩ := q
          obtain ⟨rfl,room,fresh⟩ := ok
          simpa [atSlot,usable,room,fresh] using pivot h allowed f m k s (accept m) room fresh
        · simp [atSlot,ok,PMF.bind_const]
end Foundations.FDHAdaptiveGuess
