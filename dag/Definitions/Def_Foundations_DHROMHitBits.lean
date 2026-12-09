import Definitions.Def_Foundations_DHROMQueryLoss

/-! # Concrete ROM hit bounds under either interactive DH assumption
The multiplicative loss counts public calls of the hash client. Both
challenge games use the same log position across exponents and coins. -/
namespace Foundations.DHROMHitBits
open SigabaNeo Cslib ROM DLog DHSigncryptionROM DHROMChallengeInversion DHROMQueryLoss

theorem bound : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (bits : ℕ) (A : Machine 1)
    (pre post : ℕ → ℕ → List Word) (slot : ℕ), (∀ a b,(pre a b).length=slot) →
    ICDH G bits ∨ I2CDH G bits →
    WinBits bits (A.time*(K*(1+h.maxInput+h.outLen+A.cost+slot)^d))
      (prob (rows h A G) (fun r => coordinateAt G pre post r ∈ r.2.2)) := by
  obtain ⟨K,d,cost⟩ := uniform
  refine ⟨K,d,?_⟩
  intro h G bits A pre post slot field hard
  obtain ⟨j,hj,w⟩ := loss h G A pre post slot field
  have budget := cost h A j slot hj
  let U := DHROMChallengeInversion.unary h A j slot
  let V := binary h A j slot
  let g := challenge G (fun _ b _ => b) U
  have wl : (2:ℝ)^bits*prob g (fun z => z.1=z.2) ≤ (K*(1+h.maxInput+h.outLen+A.cost+slot)^d : ℕ) := by
    rcases hard with H|H
    · exact (H U).trans (by exact_mod_cast Nat.le_trans (Nat.le_add_right ..) budget)
    · have eq := games h G A j slot
      have z := H V
      unfold WinBits at z
      change _ * prob (challenge G _ (binary h A j slot)) _ ≤ _ at z
      rw [eq.2,←eq.1] at z
      exact z.trans (by exact_mod_cast Nat.le_trans (Nat.le_add_left ..) budget)
  unfold WinBits
  push_cast
  push_cast at wl
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left w (by positivity : 0≤(2:ℝ)^bits)
    _ = (A.time:ℝ)*((2:ℝ)^bits*prob g (fun z => z.1=z.2)) := by dsimp [g,U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left wl (by positivity)
end Foundations.DHROMHitBits
