import Definitions.Def_Foundations_MerkleOnlineGame

open Foundations Foundations.MerkleOnlineGame SigabaNeo Cslib Foundations.MerkleSlotSimulation Foundations.MerkleTreeOracle

theorem solution (pool : ℕ → (List Bool) × (List Bool)) (pk sk : (List Bool)) (g : ℕ) (serial : (List Bool) → (List Bool)) (sign : (List Bool) → (List Bool) → (List Bool) → (List Bool))
    (S : Machine) (law : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    {α : Type} (A : ProbOracleComp (SignReply (List Bool) (List Bool) (List Bool) (List Bool)) α) (seen : Visits (List Bool)) :
    (ProbOracleComp.runWith (reference pool pk sk g serial sign) A seen).map
        (fun z=>(z.1,store pool pk g z.2,())) =
      ProbOracleComp.runWith (oracle pool pk g serial S (host sign sk)) A (store pool pk g seen,()) := by
  exact Foundations.MerkleOnlineGame.adaptive pool pk sk g serial sign S law A seen
