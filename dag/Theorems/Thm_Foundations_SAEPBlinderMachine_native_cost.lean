import Definitions.Def_Foundations_SAEPBlinderMachine

namespace Foundations.SAEPBlinderMachine
open SigabaNeo Cslib ROM SigabaNeo.Lattices.Algo SealedTagFreshMachine
open SAEPInstanceTransfer SAEPDyadicBlinders GGMHM GlueP ElGamalM


theorem native_cost : ∃ K d : ℕ,∀ rp,(machine rp).cost≤K*(rp.primeBits+1)^d := by
  sorry

end Foundations.SAEPBlinderMachine
