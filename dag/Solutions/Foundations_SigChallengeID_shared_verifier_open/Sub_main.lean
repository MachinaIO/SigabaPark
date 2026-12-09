import Definitions.Def_Foundations_SigChallengeIDSharedOpenPorts

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDVerifierOpenPort SigChallengeIDSharedOpenPorts SigChallengeIDJournalFrame SigChallengeIDSessionInvariant

theorem solution
    {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (weak : Bool) (n T : ℕ) (q vk saved : W) (s : ID.GameState) (sig : W → PMF W) (dec : W → W → PMF W)
    (ok : valid n s) (hq : q.length≤T) (ht : (packet vk saved s).length≤T) :
    Relay.FwdRuns O (SigChallengeIDVerifierOpenPort.routine ops weak n (bound n T) T) (outer q [] (packet vk saved s))
      (fun u => (SigChallengeIDSession.handler (active weak) n sig dec (4,q) s).map
        (fun r => (outer q r.1 (packet vk saved r.2),u))) := by
  exact SigChallengeIDSharedOpenPorts.verifier_run O weak n T q vk saved s sig dec ok hq ht
