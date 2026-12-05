import Definitions.Def_Foundations_OkamotoClockedFork

namespace Foundations.OkamotoClockedFork
open SigabaNeo Cslib DLog OkamotoClockedInverter SigmaActiveFiveFork MerkleBounds
open GQTape RSAHashStages RSAHashWires ShamirRoot SchnorrM SchnorrM.SchnorrImpl OkamotoCollisionTape

theorem _root_.solution (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (t : ℕ) (F : Machine) (h : ZMod P.q) :
    (stage P v t F).M.run (P.elt h.val)=(Okamoto.drawPair P.q t).bind fun ab =>
      let key := OkamotoSampledFork.packet P v h ab
      let H := P.elt h.val
      (F.run (input P H key)).bind fun out =>
        (post P v).M.run (encodeTuple [SigmaReplayFixedWidth.norm (pairLen P) out,key,H]) := by
  apply run <;> assumption

end Foundations.OkamotoClockedFork
