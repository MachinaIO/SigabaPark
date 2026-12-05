import Definitions.Def_Foundations_SigChallengeIDControlPorts

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts

theorem solution
    {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (last : Bool)
    (pw : W) (B T : ℕ) (q vk saved rest : W) (phase : Bool) (hv : vk.length≤B) (hs : saved.length≤B)
    (hq : q.length≤T) (hp : (pack phase vk saved rest).length≤T) :
    Relay.FwdRuns O (port ops (selectP last pw B) T) (tapes q [] (pack phase vk saved rest))
      (fun u => PMF.pure (tapes q (if last then saved else encodeTuple [pw,vk]) (pack phase vk saved rest),u)) := by
  exact SigChallengeIDControlPorts.select_port O last pw B T q vk saved rest phase hv hs hq hp
