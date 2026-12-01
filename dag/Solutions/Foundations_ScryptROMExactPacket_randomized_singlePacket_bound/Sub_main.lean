import Definitions.Def_Foundations_ScryptROMRandomPacket

open Foundations Foundations.ScryptROMExactPacket
open ScryptParallelROM Cslib.Probability.PMF
variable {R : Type} [Fintype R]

theorem solution (n d : ℕ) (hd : 0<d) (room : d^2*(d+1)<2^n)
    (μ : PMF R) (A : R → Batch n) (p : ℝ) (hw : ∀ h, p≤success (d:=d) μ A h) :
    (2*p-1)*n*d^2 ≤ ∑ r, (μ r).toReal*(A r).memory := by
  exact Foundations.ScryptROMExactPacket.random_memory n d hd room μ A p hw
