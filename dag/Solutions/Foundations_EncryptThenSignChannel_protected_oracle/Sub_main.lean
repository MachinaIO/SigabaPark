import Definitions.Def_Foundations_EncryptThenSignChannel

open Foundations Foundations.EncryptThenSignChannel SigabaNeo Foundations.SignatureExchangeDriver

theorem solution {σ : Type} (g : Config) (A : Machine 1) (R : ℕ)
    (sign : Fin 1 × W → StateT σ PMF W) (bound : ∀ c s z,z∈(sign (0,encodeTuple [c,g.rid]) s).support →
      z.1.length≤R) (u : σ) (x : W) :
    (adapter g A R).runWith sign x u =
    A.runWith (fun q s => (encrypt g q.2).bind fun c => (sign (0,encodeTuple [c,g.rid]) s).map
      fun z => (encodeTuple [c,z.1],z.2)) x u := by
  exact Foundations.EncryptThenSignChannel.execution g A R sign bound u x
