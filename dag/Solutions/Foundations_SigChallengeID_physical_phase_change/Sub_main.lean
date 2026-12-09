import Definitions.Def_Foundations_SigChallengeIDControlPorts

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts

theorem solution
    {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (q vk saved rest : W) (phase : Bool) (T : ℕ) (hq : q.length≤T) (hp : (pack phase vk saved rest).length≤T) :
    Relay.FwdRuns O (port ops beginP T) (tapes q [] (pack phase vk saved rest))
      (fun u => PMF.pure (tapes q [] (pack true vk saved rest),u)) := by
  exact SigChallengeIDControlPorts.begin_port O q vk saved rest phase T hq hp
