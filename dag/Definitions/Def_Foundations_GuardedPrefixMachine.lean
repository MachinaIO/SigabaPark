import Definitions.Def_Foundations_GuardedPrefixHistory

/-! # Bounded native detector for distinct requests with prefix-comparable encodings -/
namespace Foundations.GuardedPrefixMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open GuardedPrefixHistory (history bit scan flags)
open GuardedPrefixTape (W)
noncomputable def machine (B t C : ℕ) := parseM [9,8,10] (scan B t) (C+1) (6*C+3)
theorem law (B t C : ℕ) (q e : W) (xs : List (W × W)) (hq : q.length≤C) (he : e.length≤C)
    (hh : (history xs).length≤C) (ht : xs.length≤t) (hw : ∀ z ∈ xs,z.1.length<B ∧ z.2.length<B) :
    (machine B t C).run (encodeTuple [q,e,history xs])=PMF.pure [bit q e xs] := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  exact GuardedPrefixHistory.run _ _ _ _ _ _ (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) ht hw
theorem budget (B t C : ℕ) : (machine B t C).cost ≤ KM*(6*C+3+3*(8*(C+1)+2)+(scan B t).pcount+2)^2 :=
  cost_parseM_le _ (flags ..).1 _ _
end Foundations.GuardedPrefixMachine
