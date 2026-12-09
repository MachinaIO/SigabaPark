import Definitions.Def_Foundations_SigChallengeIDVerifierOpenPort

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts SigChallengeIDSessionInvariant SigChallengeIDJournalFrame SigChallengeIDVerifierJournal SigChallengeIDVerifierOpenPort

theorem solution
    {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (weak : Bool) (n B T : ℕ)
    (q vk saved : W) (s : ID.GameState) (sig : W → PMF W) (dec : W → W → PMF W)
    (ok : valid n s) (hq : q.length≤T) (ht : (packet vk saved s).length≤T)
    (hv : vk.length≤B) (hs : saved.length≤B) (hl : s.provers.length≤B) (hx : s.verifiers.length≤B)
    (hj : (journal s.verifiers).length+2*n+6≤B) :
    Relay.FwdRuns O (routine ops weak n B T) (outer q [] (packet vk saved s))
      (fun u => (SigChallengeIDSession.handler (active weak) n sig dec (4,q) s).map (fun r =>
        (outer q r.1 (packet vk saved r.2),u))) := by
  exact SigChallengeIDVerifierOpenPort.forwards O weak n B T q vk saved s sig dec ok hq ht hv hs hl hx hj
