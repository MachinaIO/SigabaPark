import Definitions.Def_Foundations_SAEPTerminalNumerator
namespace Foundations.SAEPTerminalNumerator
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing RSAHashStages RSAHashWires ShamirRoot MerkleBounds
theorem _root_.solution (w k t n : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (u v : (ZMod n)ˣ)
    (r s : ROM.Word) (hr : r.length≤t) :
    let R := SAEPPlusRSA.number r
    let S := SAEPPlusRSA.number s
    (algorithm w k t).M.run (resultPacket w t n R (u:ZMod n).val (recovery n k u v R S)) =
      PMF.pure (SAEPDriverTransfer.decoded w n k u v R S) := by
  exact SAEPTerminalNumerator.decoded w k t n hn hw u v r s hr
end Foundations.SAEPTerminalNumerator
