import Definitions.Def_Foundations_SchnorrID_SimSpecOracle
import Definitions.Def_Foundations_IDRepeatedGuess
import Definitions.Def_Foundations_SigmaBitGuess
/-! # Finite-bit selection of the marked native verifier
Excess indices abort. Every winning execution has a first accepting slot,
whose canonical index word is sampled with exactly the displayed dyadic mass. -/
namespace Foundations.IDRepeatedHost
open SigabaNeo Cslib SigabaNeo.Lattices.Algo
open scoped ENNReal
noncomputable def guessed (r w : ℕ) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :=
  ((SigmaORView.coins w).M.run []).bind fun bits =>
    if h : val bits<r then external ⟨val bits,h⟩ p I A else PMF.pure false
theorem finite_guess (r w : ℕ) (cap : r≤2^w) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :
    ((real r p I A).map (fun a => (winner a.2.2).isSome) true)*(2^w : ℝ≥0∞)⁻¹ ≤ guessed r w p I A true := by
  rw [←SigmaBitGuess.exact_guess w r (real r p I A) (fun a => winner a.2.2)]
  unfold guessed SigmaBitGuess.trial
  apply SigmaMachineRewind.mono_bind
  intro bits _
  by_cases h : val bits<r
  · rw [dif_pos h,selected]
    simp only [←PMF.bind_pure_comp]
    apply SigmaMachineRewind.mono_bind
    intro a _
    cases eq : winner a.2.2 with
    | none => simp [Function.comp_def,eq,PMF.pure_apply]
    | some j =>
      by_cases b : bits=toBits w j.val
      · have v : val bits=j.val := b ▸ ModArith.toBits_lt_val (lt_of_lt_of_le j.isLt cap)
        have idx : (⟨val bits,h⟩ : Fin r)=j := Fin.ext v
        have ok := List.find?_some (p:=fun i => (a.2.2 i).won) eq
        have hit : (a.2.2 ⟨val bits,h⟩).won=true := idx ▸ ok
        change _ ≤ PMF.pure ((a.2.2 ⟨val bits,h⟩).won) true
        rw [hit]
        simp [Function.comp_def,eq,b]
      · simp [Function.comp_def,eq,b,PMF.pure_apply]
  · rw [dif_neg h]
    have never (a : W × State r) : ((winner a.2.2).any (fun j => decide (bits=toBits w j.val)))=false := by
      cases eq : winner a.2.2 with
      | none => rfl
      | some j =>
        have ne : bits≠toBits w j.val := by
          intro b
          apply h
          rw [b,ModArith.toBits_lt_val (lt_of_lt_of_le j.isLt cap)]
          exact j.isLt
        simp [ne]
    rw [SchnorrID.map_eq_pure_of_const _ _ false (fun a _ => never a)]
end Foundations.IDRepeatedHost
