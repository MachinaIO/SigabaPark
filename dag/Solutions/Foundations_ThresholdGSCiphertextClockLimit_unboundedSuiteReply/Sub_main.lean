import Definitions.Def_Foundations_ThresholdGSCiphertextClockLimit

open Foundations Foundations.ThresholdGSCiphertextClockLimit
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSStrongWordClock
variable {G S : Type} [CommGroup G] {q ops : ℕ} [Fact q.Prime]

theorem solution (I : Suite G q) (H : Word → Word) (g pk : G) (code : G → Word)
    (B : ℕ) (x : Word) :
    ∃ J : Suite G q, ∀ (M : Machine ops) (O : ROMReachableReplay.Host ops S) (s : S),
      M.cost≤B → (M.runWith O x s).map Prod.fst ≠ answer J H g pk code := by
  exact Foundations.ThresholdGSCiphertextClockLimit.noFullReply I H g pk code B x
