import Definitions.Def_Foundations_SignatureExchangeDriver

open Foundations Foundations.SignatureExchangeDriver SigabaNeo

theorem solution {σ : Type} (p : Ports) (A : Machine 1) (h : Law p A.time)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    (machine p A).runWith O x u=A.runWith (oracle h O) x u := by
  exact Foundations.SignatureExchangeDriver.run p A h O x u
