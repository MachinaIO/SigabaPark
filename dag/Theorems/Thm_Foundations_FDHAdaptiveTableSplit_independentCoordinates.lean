import Definitions.Def_Foundations_FDHAdaptiveTableSplit

open Foundations FDHAdaptiveTableSplit
open SigabaNeo Cslib ROM FDHWholeOracle FDHGeneratedKeyGame FDHSignatureExperiment

/-- In the full ROM forgery game, auxiliary public coordinates may be sampled independently before the signing coordinates while preserving all generated-key and adaptive query correlations. -/
theorem Foundations.FDHAdaptiveTableSplit.independentCoordinates {h : ROM.Params} (p : Signature.Params) (i : ROMSignature.Implementation) (lim : Option ℕ)
    (A : Machine 2) (P : Row (h:=h) → Prop) [DecidablePred P] :
    ROMSignature.forgeExp h p i lim A =
      (Probability.PMF.pi (fun _ : {a // ¬P a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind fun outside =>
      (Probability.PMF.pi (fun _ : {a // P a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind fun inside =>
      let f := merge P inside outside
      (eval h f (keys i p)).bind fun k =>
        (A.runWith (FDHGeneratedKeyGame.channel h f i p lim k.2) (encodeTuple [Signature.paramsWord p,k.1]) []).bind (outcome h f p i k.1) := by sorry
