import Definitions.Def_Foundations_ThresholdBLSShapePacket

open Foundations Foundations.ThresholdBLSShapePacket
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdSpanTape
open ThresholdBLSGroupedKernel ThresholdBLSSource ThresholdBLSRuntimeGroups
variable {q : ℕ} [Fact q.Prime]
variable (counts : (n d : ℕ) → Fin n → ℕ) (M : (n d : ℕ) → Row (counts n d) → Linear q d)

theorem solution (w N D R B : ℕ) : (machine counts M w N D R B).cost≤
    GGMHM.KM*(B+4*(8*(B+1)+2)+(N+1)*((D+1)*(cap w N D R+6)+4)+2)^2 := by
  exact Foundations.ThresholdBLSShapePacket.cost counts M w N D R B
