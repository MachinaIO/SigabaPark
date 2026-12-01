import Definitions.Def_Foundations_ThresholdGSStrongReplyLimit

open Foundations Foundations.ThresholdGSStrongReplyLimit
open SigabaNeo Cslib ROM ROMStatefulDriver ThresholdGSROMCCA ThresholdGSStrongWordClock
open ThresholdGSCiphertextClockLimit
variable {G S : Type} [CommGroup G] {q a e : ℕ} [Fact q.Prime]

theorem Foundations.ThresholdGSStrongReplyLimit.fixedDispatcherLimit (I : Suite G q) (H : Word → Word) (g pk : G)
    (code : G → Word) (parse : Word → Option G) (bit : Bool) (dec : G → G)
    (F : Plan 6 3) (L : ℕ) (st : Word) (ban : Finset Word) :
    ∃ J : Suite G q,
      let O := ports (ThresholdGSROMCCA.host J H g pk bit none (fun v => pure (some (dec v)))) code parse
      let request := encodeTuple [([] : Word),[],[]]
      ((ROMStatefulDriver.host F L O (2,request) (st,ban)).map Prod.fst) ≠
        (O (1,request) ban).map Prod.fst := by
  sorry
