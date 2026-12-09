import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_ThresholdReductionSetupTape

/-! Per-query random exponent sampling on an adaptive, clocked adversary.
The bound includes the private oracle state and the output at timeout. -/
namespace Foundations.ThresholdAdaptivePrecision
open SigabaNeo SigabaNeo.Inline Cslib Turing MultiTapeMachine Probability
open scoped ENNReal
abbrev Word := List Bool
variable {k ops : ℕ} {S σ : Type} {x : Word}
abbrev Oracle (ops : ℕ) (σ : Type) := Fin ops × Word → StateT σ PMF Word

theorem from_config (M : MultiTapePTM k Bool S (Fin ops)) (O P : Oracle ops σ)
    {ε : ℝ≥0∞} (h : ∀ q s, CloseTo (O q s) (P q s) ε) (r : ℕ)
    (c : Config k Bool S (Fin ops) x) (s : σ) :
    CloseTo (ProbOracleComp.runWith O (M.runOracleConfigFrom r c) s)
      (ProbOracleComp.runWith P (M.runOracleConfigFrom r c) s) (r*ε) := by
  induction r generalizing c s with
  | zero => simp only [law_zero,Nat.cast_zero,zero_mul,CloseTo.refl]
  | succ r ih =>
    cases hs : c.tapes.state with
    | none => rw [law_halted _ _ _ _ _ hs,law_halted _ _ _ _ _ hs]; exact (CloseTo.refl _).mono zero_le
    | some q =>
      rw [law_succ_live _ _ _ _ _ hs,law_succ_live _ _ _ _ _ hs,Nat.cast_succ,add_mul,one_mul]
      apply CloseTo.bind_right
      intro bit _
      cases ht : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step ac sy mv => exact (ih (c.step ac sy mv) s).mono le_self_add
      | query o u =>
        simp only [stepLaw]
        rw [add_comm]
        exact (h _ s).bind (fun z _ => ih (c.receive o u z.1) z.2)

theorem run (A : Machine ops) (O P : Oracle ops σ) {ε : ℝ≥0∞}
    (h : ∀ q s, CloseTo (O q s) (P q s) ε) (w : Word) (s : σ) :
    CloseTo (A.runWith O w s) (A.runWith P w s) (A.time*ε) := by
  rw [OutQ.runWith_eq_map,OutQ.runWith_eq_map]
  exact (from_config A.machine O P h A.time _ s).map _

theorem sampled {q : ℕ} [Fact q.Prime] (A : Machine ops) (b k : ℕ)
    (localStep : Fin ops × Word → σ → (Fin k → ZMod q) → PMF (Word × σ))
    (forward : Oracle ops σ) (localPort : Fin ops → Bool) (w : Word) (s : σ) :
    let O (u : PMF (Fin k → ZMod q)) : Oracle ops σ := fun x t =>
      if localPort x.1 then u.bind (localStep x t) else forward x t
    CloseTo (A.runWith (O (LinearSigma.draws q b k)) w s)
      (A.runWith (O (Cslib.Probability.PMF.uniformOfFintype _)) w s)
      (A.time*((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b))) := by
  intro O
  apply run
  intro x t
  by_cases hh : localPort x.1
  · simpa [O,hh] using (ThresholdReductionSetupTape.draws_close (q := q) b k).bind_left (localStep x t)
  · simp only [O,hh,ite_false]
    exact (CloseTo.refl _).mono zero_le

end Foundations.ThresholdAdaptivePrecision
