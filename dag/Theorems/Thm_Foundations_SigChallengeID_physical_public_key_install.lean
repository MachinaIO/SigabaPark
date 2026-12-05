import Definitions.Def_Foundations_SigChallengeIDControlPorts

open Foundations SigabaNeo Cslib SigChallengeIDControlPorts Turing.MultiTapeTM

theorem Foundations.SigChallengeID.physical_public_key_install
    {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (params vk : W) (B T : ℕ) (hv : (frame vk).length≤B) (hq : (encodeTuple [params,vk]).length≤T) :
    let q := encodeTuple [params,vk]
    Relay.FwdRuns O (port ops (setupP (frame params).length B) T) (tapes q [] [])
      (fun u => PMF.pure (tapes q [] (pack false vk [] []),u)) := by
  sorry
