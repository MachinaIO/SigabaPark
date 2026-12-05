import Definitions.Def_Foundations_SigChallengeIDControlPorts

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts Turing.MultiTapeTM

theorem solution
    {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (params vk : W) (B T : ℕ) (hv : (frame vk).length≤B) (hq : (encodeTuple [params,vk]).length≤T) :
    let q := encodeTuple [params,vk]
    Relay.FwdRuns O (port ops (setupP (frame params).length B) T) (tapes q [] [])
      (fun u => PMF.pure (tapes q [] (pack false vk [] []),u)) := by
  exact SigChallengeIDControlPorts.setup_port O params vk B T hv hq
