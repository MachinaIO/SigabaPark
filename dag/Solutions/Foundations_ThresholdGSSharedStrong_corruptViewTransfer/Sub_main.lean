import Definitions.Def_Foundations_ThresholdGSSharedStrong

open Foundations Foundations.ThresholdGSSharedStrong
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdElGamalFull ThresholdGSProgrammedReconstruction
open ThresholdGSProgrammedShares Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G] {S : Type}

theorem solution (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (code : G ↪ Word) (issue : Word → StateT S PMF Word)
    (I : Suite G q) (H : Word → StateT S PMF Word) (g : G) (order : ∀ v : G,v^q=1)
    (bit : Bool) (A : Adv q L G) (start : S) :
    reduced p L code issue I H g bit A start = hybrid p L code issue I H g bit A start := by
  exact Foundations.ThresholdGSSharedStrong.shared_hybrid p L hL code issue I H g order bit A start
