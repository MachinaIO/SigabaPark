import Definitions.Def_Foundations_RSABlinderTrial

open Foundations Foundations.RSABlinderTrial SigabaNeo

theorem Foundations.RSABlinderTrial.quartic_cost (w e b : ℕ) : (machine w e b).cost≤(8018*400^4+1038*3^42*80000^2)*(w+e.size+1)^4 := by
  sorry
