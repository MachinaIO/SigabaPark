import Definitions.Def_Foundations_SAEPTerminalRatio
namespace Foundations.SAEPTerminalRatio
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ROM
open GGMHM GlueP RSAHashStages RSAHashWires MerkleBounds SAEPBlindedPredictions
theorem _root_.solution (w E t n y e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (u v : (ZMod n)ˣ)
    (r s : Word) (hr : r.length≤t) (hs : s.length≤t) :
    let c := ctx w E n y (u:ZMod n).val (v:ZMod n).val e
    let a := (v/u : (ZMod n)ˣ)
    (machine w E t).run (encodeTuple [s,r,c])=
      PMF.pure (encodeTuple [MultiTapeTM.frame (encodeTuple [toBits w (a : ZMod n).val])++c,s,r]) := by
  exact SAEPTerminalRatio.run w E t n y e hn hw u v r s hr hs
end Foundations.SAEPTerminalRatio
