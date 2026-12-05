import Definitions.Def_Foundations_ThresholdGSROMProofShares

open Foundations Foundations.ThresholdGSROMProofShares Foundations.ThresholdElGamalFull Foundations.ROMProofQueryGame Foundations.ROM Cslib.Crypto.Protocols.SecretSharing SigabaNeo

theorem solution {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G] (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (sim : Simulator) (pw : Word) (code : G ↪ Word)
    (parse : Word → Option (G × List (Fin N))) (g : G) (order : ∀ v : G, v^q=1)
    (a : ZMod q) (r : Shamir.Randomness p) (A : Machine 2) (input st : Word) :
    A.runWith (shareHost sim pw code parse
      (publicShares p L g (power g a) (fun j => Shamir.share p r a j))
      (fun v => publicShares p L v (power v a) (fun j => Shamir.share p r a j))) input st =
    A.runWith (shareHost sim pw code parse (fun i => power g (Shamir.share p r a i))
      (fun v i => power v (Shamir.share p r a i))) input st := by
  exact adaptive_reports p L hL sim pw code parse g order a r A input st
