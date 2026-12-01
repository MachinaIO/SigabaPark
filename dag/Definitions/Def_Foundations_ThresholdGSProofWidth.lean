import Definitions.Def_Foundations_ThresholdGSROMCCA
import Definitions.Def_Foundations_ElGamal_Machines

/-! # Ciphertext proof width in the GS suite interface
At fixed group and field parameters the ciphertext prover can emit any prescribed
number of bits. A physical implementation reproducing that component needs at
least that many steps even when the witness and statement stay fixed. -/
namespace Foundations.ThresholdGSProofWidth
open SigabaNeo Cslib ROM ThresholdGSROMCCA
variable {G : Type} {q : ℕ}

def padded (I : Suite G q) (n : ℕ) : Suite G q :=
  {I with prove := fun _ _ => pure (List.replicate n true)}

theorem noBound (I : Suite G q) (a : ZMod q) (z : G × G × G) (H : Word → Word)
    (x : Word) (B : ℕ) :
    ∃ J : Suite G q, ∀ M : Machine, M.cost ≤ B →
      M.run x ≠ evalH H (J.prove a z) := by
  refine ⟨padded I (B+1),?_⟩
  intro M hc eq
  have mem : List.replicate (B+1) true ∈ (M.run x).support := by
    rw [eq]
    change _ ∈ (PMF.pure _).support
    simp
  have len := (ElGamalM.length_le_time_of_mem M x _ mem).trans ((Machine.time_le_cost M).trans hc)
  simp at len

end Foundations.ThresholdGSProofWidth
