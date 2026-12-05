import Definitions.Def_Foundations_SigmaStoredOrRelay

namespace Foundations.SigmaStoredOrRelay
open SigabaNeo Cslib SigmaStoredOrPorts
open SigmaStoredOrCapture (Wd)

theorem installed_commitment_relay {U : Type} (A : Machine 3) (L : ℕ) (base x : Wd) (O : Fin 3 × Wd → StateT U PMF Wd) (u : U) :
    (machine A L base).runWith O x u=(A.runWith (joint O L base) x ([],u)).map fun z => (z.1,z.2.2) := by
  apply Foundations.SigmaStoredOrRelay.run <;> assumption

end Foundations.SigmaStoredOrRelay
