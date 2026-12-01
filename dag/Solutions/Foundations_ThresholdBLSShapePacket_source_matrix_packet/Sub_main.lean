import Definitions.Def_Foundations_ThresholdBLSShapePacket

open Foundations Foundations.ThresholdBLSShapePacket
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdSpanTape
open ThresholdBLSGroupedKernel ThresholdBLSSource ThresholdBLSRuntimeGroups
variable {q : ℕ} [Fact q.Prime]
variable (counts : (n d : ℕ) → Fin n → ℕ) (M : (n d : ℕ) → Row (counts n d) → Linear q d)

theorem solution (w N D R B : ℕ) (c : Choice) (hn : c.n≤N) (hd : c.d≤D) (hb : c.word.length≤B) :
    (machine counts M w N D R B).run c.word=PMF.pure (packet counts M w D R c.n c.d) := by
  exact Foundations.ThresholdBLSShapePacket.run counts M w N D R B c hn hd hb
