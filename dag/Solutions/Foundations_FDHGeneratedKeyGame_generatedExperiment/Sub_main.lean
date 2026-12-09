import Definitions.Def_Foundations_FDHGeneratedKeyGame

open Foundations FDHGeneratedKeyGame
open SigabaNeo Cslib ROM FDHWholeOracle FDHSignatureExperiment

/-- The full ROM forgery game is the table average of the native key generator, adaptive signing and public queries, and verification under the generated key. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (A : Machine 2) :
    ROMSignature.forgeExp h p i lim A=
      (Probability.PMF.pi (fun _ : Address h.maxInput => Probability.PMF.uniformOfFintype (BitString h.outLen))).bind
      fun f => (eval h f (keys i p)).bind fun k =>
        (A.runWith (FDHGeneratedKeyGame.channel h f i p lim k.2) (encodeTuple [Signature.paramsWord p,k.1]) []).bind (outcome h f p i k.1) := by
  exact FDHGeneratedKeyGame.generated h p i lim A
