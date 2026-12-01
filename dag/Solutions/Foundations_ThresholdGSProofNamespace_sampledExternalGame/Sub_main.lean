import Definitions.Def_Foundations_ThresholdGSProofNamespace

open Foundations Foundations.ThresholdGSProofNamespace
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdGSSeparatedReduction
open ThresholdGSProgrammedReconstruction ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing
variable {G S : Type} [CommGroup G] {q N : ℕ} [Fact q.Prime]

theorem solution (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (tables : PMF (Word → Word)) (localH : Word → StateT S PMF Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S) :
    (tables.bind fun H => reduced p L code issue (suite I) (combined H localH) g bit A start) =
      tables.bind fun H => game p L code issue I H localH g bit A start := by
  exact Foundations.ThresholdGSProofNamespace.sampled p L code issue I tables localH g bit A start
