import Definitions.Def_Foundations_SigChallengeIDSlotInvariant

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDSlotOpening SigChallengeIDSlotClosing SigChallengeIDSlotInvariant

theorem Foundations.SigChallengeID.physical_slot_retirement
    {α U : Type} {ops : ℕ} (O : Fin ops × W → StateT U PMF W)
    (slots : List (Option α)) (idx : W) (B : ℕ) (hi : idx.length≤B) (hs : slots.length≤B) :
    Relay.FwdRuns O (port ops (SigChallengeIDSlotClosing.program B) B) (SigChallengeIDSlotClosing.bank idx [] (bits slots))
      (fun u => PMF.pure (SigChallengeIDSlotClosing.bank idx (transition slots idx).1 (bits (transition slots idx).2),u)) := by
  sorry
