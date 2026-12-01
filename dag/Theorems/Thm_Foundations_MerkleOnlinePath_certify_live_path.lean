import Definitions.Def_Foundations_MerkleOnlinePath

open Foundations Foundations.MerkleOnlinePath SigabaNeo Cslib Foundations.MerkleSlotSimulation Foundations.MerkleVisitTable Foundations.IndexedSignatureTree

theorem Foundations.MerkleOnlinePath.certify_live_path (pool : ℕ → (List Bool) × (List Bool)) (pk sk : (List Bool)) (g : ℕ) (seen : Visits (List Bool))
    (sign : (List Bool) → (List Bool) → (List Bool) → (List Bool)) (S : Machine) (localLaw : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    (F : List (List Bool) → PMF (Bool × (List Bool))) (serial : (List Bool) → (List Bool)) (m : (List Bool)) (v p : List (List Bool))
    (read : ∀ n∈touched v p,F n=PMF.pure (payload pool pk g (seen.idxOf n))) :
    path S (host sign sk) F serial m v p ()=PMF.pure (signPath (paired pool pk sk g seen) serial sign m v p,()) := by
  sorry
