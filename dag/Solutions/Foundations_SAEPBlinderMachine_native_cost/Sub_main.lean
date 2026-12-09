import Definitions.Def_Foundations_SAEPBlinderMachine

namespace Foundations.SAEPBlinderMachine
open SigabaNeo Cslib ROM SigabaNeo.Lattices.Algo SealedTagFreshMachine
open SAEPInstanceTransfer SAEPDyadicBlinders GGMHM GlueP ElGamalM


theorem _root_.solution : ∃ K d : ℕ,∀ rp,(machine rp).cost≤K*(rp.primeBits+1)^d := by
  exact uniform

end Foundations.SAEPBlinderMachine
