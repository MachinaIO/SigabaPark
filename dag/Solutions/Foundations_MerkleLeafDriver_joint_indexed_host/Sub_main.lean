import Definitions.Def_Foundations_MerkleLeafDriver

open Foundations Foundations.MerkleLeafDriver SigabaNeo Cslib Foundations.SignatureExchangeDriver

theorem solution {σ C : Type} (A : Machine 1) (w d R : ℕ) (pack : C → W)
    (host : W × List (Fin (2^w)) → StateT σ PMF C) (O : Fin 1 × W → StateT σ PMF W)
    (wire : ∀ m r s,r.length=d*w → O (0,encodeTuple [m,r]) s =
      (host (m,List.ofFn (MerkleLeafCoins.decode w d r)) s).map (fun z => (pack z.1,z.2)))
    (len : ∀ q s z,z∈(host q s).support → (pack z.1).length≤R) (x : W) (u : σ) :
    (adapter A w d R).runWith O x u=A.runWith (indexed w d pack host) x u := by
  exact Foundations.MerkleLeafDriver.execution A w d R pack host O wire len x u
