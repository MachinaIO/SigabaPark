import Definitions.Def_Foundations_MerkleOnlineForgery

open Foundations Foundations.MerkleOnlineForgery SigabaNeo Cslib Cslib.Probability.PMF Foundations.MerkleSlotExperiment Foundations.MerkleSlotExtraction

theorem solution {Coins : Type} [Fintype Coins] [Nonempty Coins] (gen : Coins → (List Bool) × (List Bool)) (fallback : (List Bool) × (List Bool))
    (b : MerkleNativeForgeryGame.Budget) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (sign : (List Bool) → (List Bool) → (List Bool) → (List Bool))
    (S : Machine) (law : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    (verify : MerkleNativeForgeryGame.Verify) (A : Attacker (List Bool) (List Bool) (List Bool) (List Bool))
    (fit : ∀ v∈(honestViews gen fallback (Q*d) id sign A).support,good id verify d Q v → MerkleNativeForgeryGame.Fits b v) :
    ((honestViews gen fallback (Q*d) id sign A).map (test (good id verify d Q))) true ≤
      (Q*d:ℕ)*(((uniformOfFintype (Fin (Q*d))).bind fun g =>
        (game gen fallback g id sign S A).bind fun v=>MerkleNativeForgeryGame.trial b d verify v g.val) true) := by
  exact Foundations.MerkleOnlineForgery.reduction gen fallback b d Q hd sign S law verify A fit
