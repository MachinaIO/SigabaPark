import Definitions.Def_Foundations_SigChallengeIDProverOpenPort

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDSlotOpening SigChallengeIDProverOpenPort

theorem solution
    {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (B T : ℕ)
    (q vk saved journal : W) (s : ID.GameState) (hv : vk.length≤B) (hs : saved.length≤B)
    (hj : journal.length≤B) (hp : s.provers.length≤B) (hq : q.length≤T) (ht : (packet vk saved journal s).length≤T) :
    Relay.FwdRuns O (port ops (SigChallengeIDProverOpenPort.program B) T) (bank q [] (packet vk saved journal s))
      (fun u => PMF.pure (bank q (reply s).1 (packet vk saved journal (reply s).2),u)) := by
  exact SigChallengeIDProverOpenPort.forwards O B T q vk saved journal s hv hs hj hp hq ht
