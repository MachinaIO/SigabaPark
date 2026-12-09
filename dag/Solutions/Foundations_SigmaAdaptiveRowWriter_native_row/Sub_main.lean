import Definitions.Def_Foundations_SigmaAdaptiveRowWriter

namespace Foundations.SigmaAdaptiveRowWriter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib IDNamedFork SigmaAdaptiveStop
open SigmaAdaptiveQueue SigmaAdaptiveHandoff SigmaReplayTapeLayout
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute

theorem _root_.solution {h : ℕ} (i : Config) (N : ℕ) (A : Machine 1) (x coins : List Bool) (v : Fin i.B → C h) (j : Fin i.B)
    (flag : Bool) (r : List Bool) (cg : coins.length=i.g) (cw : i.B*h=i.n)
    (fit : (encodeTuple [coins,full v,marks A x coins v j,[flag],r]).length ≤ N) :
    let row := rowOf i A x coins v j flag r
    (stage N i.g i.n (j.val*h)).M.run (encodeTuple [coins,full v,marks A x coins v j,[flag],r])=
      PMF.pure (encodeTuple [[row.1],row.2]) := by
  apply run <;> assumption

end Foundations.SigmaAdaptiveRowWriter
