import Definitions.Def_Foundations_OkamotoPublicSample

namespace Foundations.OkamotoPublicSample
open SigabaNeo Cslib ShamirRoot DLog OkamotoClockedInverter OkamotoPublicRouting SigmaShares
open MerkleBounds GQCost GQTape RSAHashWires RSAHashStages SchnorrM SchnorrM.SchnorrImpl

theorem _root_.solution (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (t : ℕ) (A : Machine) (h : ZMod P.q) :
    (machine P t A).run (P.elt h.val)=(Okamoto.drawPair P.q t).bind fun ab =>
      let M := Okamoto.model P v h
      (A.run (pub (P.elt h.val) (M.vword (M.linear 0 ab)))).map fun z => encodeTuple [z,M.xword ab] := by
  apply Foundations.OkamotoPublicSample.sample <;> assumption

end Foundations.OkamotoPublicSample
