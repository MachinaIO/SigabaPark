import Definitions.Def_Foundations_SigncryptionCCATransport

open Foundations Foundations.SigncryptionCCATransport SigabaNeo Cslib
open Foundations.SignatureExchangeDriver (W Law)

theorem solution {σ : Type} (p : Channels) (A : Machine 2) (h : ∀ j,Law (p j) A.time)
    (O : Fin 2 × W → StateT σ PMF W) (x : W) (s : σ) :
    (machine p A).runWith O x s=A.runWith (oracle h O) x s := by
  exact Foundations.SigncryptionCCATransport.execution p A h O x s
