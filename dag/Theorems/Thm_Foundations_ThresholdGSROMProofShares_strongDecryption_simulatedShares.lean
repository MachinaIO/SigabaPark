import Definitions.Def_Foundations_ThresholdGSROMProofShares

open Foundations Foundations.ThresholdGSROMProofShares Foundations.ThresholdElGamalFull Foundations.ROMProofQueryGame Foundations.ROM Cslib.Crypto.Protocols.SecretSharing

theorem Foundations.ThresholdGSROMProofShares.strongDecryption_simulatedShares {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G] (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (sim : Simulator) (pw : Word) (code : G ↪ Word)
    (g v : G) (hg : g^q=1) (hv : v^q=1) (a : ZMod q) (r : Shamir.Randomness p) (is : List (Fin N)) :
    reduction p L sim pw code g (power g a) v (power v a) (fun j => Shamir.share p r a j) is =
    reports sim pw code v (fun i => power g (Shamir.share p r a i))
      (fun i => power v (Shamir.share p r a i)) is := by sorry
