import Definitions.Def_Foundations_DigestMAC

open Cslib Foundations Foundations.DigestMAC

theorem solution {M D T R : Type} [DecidableEq M] [DecidableEq D]
    [DecidableEq T] (H : M → D) (coins : PMF R) (a : R → Forger M T) (S : R → ℕ → D → T)
    (V : R → D → T → Bool) (Q : ℕ)
    (budget : ∀ r ∈ coins.support, (run (fun j m => S r j (H m)) (a r) 0).2.length ≤ Q) :
    (∀ r ∈ coins.support, (run (S r) (forwarded H (a r)) 0).2.length ≤ Q) ∧
    prob coins (fun r => wins (fun m t => V r (H m) t) (run (fun j m => S r j (H m)) (a r) 0)) ≤
      prob coins (fun r => wins (V r) (run (S r) (forwarded H (a r)) 0)) +
      prob coins (fun r => collides H (findPair H (run (fun j m => S r j (H m)) (a r) 0))) := by
  constructor
  · intro r hr
    simpa [forward_law] using budget r hr
  · apply HashSign.prob_le_add
    intro r _; exact split_win H (S r) (V r) (a r)
