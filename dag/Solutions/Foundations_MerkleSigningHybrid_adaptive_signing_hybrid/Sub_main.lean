import Definitions.Def_Foundations_MerkleSigningHybrid

open Foundations Foundations.MerkleSigningHybrid SigabaNeo

theorem solution (g : Config) (A : Machine 1) (h F : W → W) (hl : ∀ z : W,z.length=g.d*g.w+1 → (h z).length=g.l)
    (gen : ∀ c : W,c.length=g.l → g.D.run c=PMF.pure (F c))
    (keyWidth : ∀ c : W,c.length=g.l → (F c).length=g.root.length) (x : W) :
    (attacker g A).runWith (PRF.evalOracle (g.d*g.w+1) (fun z => PMF.pure (h z))) x ()=
      A.runWith (host g h F) (input g) () := by
  exact Foundations.MerkleSigningHybrid.fixed g A h F hl gen keyWidth x
