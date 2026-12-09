import Definitions.Def_Foundations_RSARevealEquipment

open Foundations Foundations.RSARevealEquipment SigabaNeo

theorem Foundations.RSARevealEquipment.uniform_inverter_cost : ∃ C d : ℕ,∀ (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T : ℕ) (ms : List Bool),
    (RSARevealInverter.inverter A rp bs b T ms).cost≤C*(A.cost+2*rp.primeBits+rp.e.size+ms.length+T+1)^d := by
  sorry
