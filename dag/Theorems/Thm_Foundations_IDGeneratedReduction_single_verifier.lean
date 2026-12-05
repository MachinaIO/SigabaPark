import Definitions.Def_Foundations_IDGeneratedReduction

open Foundations
open SigabaNeo Cslib IDGeneratedBudget IDRepeatedHost
open scoped ENNReal
open Foundations.IDGeneratedReduction

/-- Boneh–Shoup, Lemma 19.6 in the uniform public-challenge verifier interface. The same attacker achieves both the guessing bound and the uniform cost bound. Its index is fixed before the key generator is run. -/
theorem Foundations.IDGeneratedReduction.single_verifier : ∃ K d : ℕ,
    (∀ (v : Job) (j : Fin v.r),(IDGeneratedMarked.machine ⟨cfg v,j,IDHonestReply.limit v.I⟩ v.A).cost≤K*(size v+1)^d) ∧
    (∀ (v : Job) [NeZero v.r] (keep : W → W → W) (g : W → W → W → W → Prop),
      (∀ k∈(ID.gen v.p v.I).support,IDDirectBridge.Laws v.p v.I v.h k.1 (keep k.1) (g k.1)) →
      ∃ j : Fin v.r,((real v.r v.p v.I v.A).map (fun a => (winner a.2.2).isSome) true)/v.r ≤
        (ID.exp v.p v.I ID.Attack.eavesdropping (IDGeneratedMarked.machine
          ⟨IDGeneratedSessions.config v.p v.I v.r v.h v.A,j,IDHonestReply.limit v.I⟩ v.A)).map (fun a => a.2.won) true) := by
  sorry
