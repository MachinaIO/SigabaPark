import Definitions.Def_Foundations_NonceChallengeAdaptive

open Foundations SigabaNeo Cslib Foundations.NonceSealTape Foundations.NonceChallengeExchange Foundations.NonceChallengeAdaptive

theorem solution {σ : Type} (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (R : ℕ) (key side : Bool) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (x : W) (u : σ) :
    (machine p E J R key side A).runWith O x u =
      (A.runWith (joint p E J A.time R key side O) x ([],u)).map (fun z => (z.1,z.2.2)) := by
  exact NonceChallengeAdaptive.run p E J R key side A O x u
