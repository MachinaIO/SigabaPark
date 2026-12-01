import Definitions.Def_Foundations_SigmaAdaptiveSplice

namespace Foundations.SigmaAdaptiveSplice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ElGamalM
open GQTape ShamirRoot RSAHashWires RSAHashStages

theorem _root_.solution (g n : ℕ) (b p : W) (hb : b.length≤g) (hp : p.length≤n) :
    (machine g n).run (job g n b p)=(uniformWord g).bind fun c => (uniformWord n).map (tapes g n b p c) := by
  apply execution <;> assumption

end Foundations.SigmaAdaptiveSplice
