import Definitions.Def_Foundations_SigmaOrSessionAccess

namespace Foundations.SigmaOrSessionAccess
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot Cascade.PacketRoute Yao.PrepWriter
open SigmaActiveFiveGame

theorem _root_.solution (N r j : ℕ) (ss : Bank) (live : j<ss.length) (bound : j≤r)
    (h : (encodeTuple [unary j,pack ss]).length≤N) :
    (access N r).M.run (encodeTuple [unary j,pack ss])=
      PMF.pure (encodeTuple [(ss.map tag).getD j [],pack (ss.set j none)]) := by
  apply retire <;> assumption

end Foundations.SigmaOrSessionAccess
