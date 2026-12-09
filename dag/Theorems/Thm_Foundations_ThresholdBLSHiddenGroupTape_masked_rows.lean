import Definitions.Def_Foundations_ThresholdBLSHiddenGroupTape

namespace Foundations.ThresholdBLSHiddenGroupTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit GGMHM ElGamalM

theorem masked_rows (w owners rows : ℕ) (ts : List Token) (pad : Word) (hw : ∀ b x,some (b,x)∈ts → x.length=w)
    (hn : ts.length≤owners+rows) (hd : (payload ts++pad).length≤rows*w) (hm : (mask ts).length≤rows) :
    (machine w owners rows).run (encodeTuple [tag ts,payload ts++pad,mask ts])=PMF.pure (output ts) := by
  sorry
end Foundations.ThresholdBLSHiddenGroupTape
