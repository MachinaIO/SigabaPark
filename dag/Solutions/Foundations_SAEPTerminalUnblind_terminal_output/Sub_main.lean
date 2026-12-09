import Definitions.Def_Foundations_SAEPTerminalUnblind
namespace Foundations.SAEPTerminalUnblind
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot MerkleBounds
theorem _root_.solution (w d n X : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (hwd : w≤d)
    (hx : X<2^d) (ok : Bool) (u : (ZMod n)ˣ) :
    (finish w d).M.run (encodeTuple [[ok],toBits w n,toBits w (u:ZMod n).val,toBits d X]) =
      PMF.pure (if ok then toBits w ((↑(u⁻¹):ZMod n)*(X:ZMod n)).val else []) := by
  exact SAEPTerminalUnblind.output w d n X hn hw hwd hx ok u
end Foundations.SAEPTerminalUnblind
