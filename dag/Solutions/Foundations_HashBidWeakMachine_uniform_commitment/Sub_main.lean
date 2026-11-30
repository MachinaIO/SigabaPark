import Definitions.Def_Foundations_HashBidWeakMachine

open Cslib Foundations Foundations.HashBidWeakMachine SigabaNeo Foundations.AdditivePad

theorem solution  (b q n : ℕ) (hn : n ≤ b) (hq : 1<q) (hw : width q ≤ b)
    (h g : Machine) (H : W → W) (G : W → Fin q) (m : Fin q)
    (hh : ∀ r, r.length = n → h.run r = PMF.pure (H r) ∧ (H r).length ≤ b)
    (hg : ∀ r, r.length = n → g.run r = PMF.pure (word q (G r).val)) :
    (HashBidSalt.commit b n (evaluate b q h g)).cost ≤
      LinearSigma.Generic.charge b (GGMHM.KM * (3*n+2)^2) *
        (500000*(TDFExchange.routeK*(b+1)^4)*(Carry.onFirstFactor (TDFExchange.cap b)*evalCost b q h.cost g.cost)) ∧
    (HashBidSalt.commit b n (evaluate b q h g)).run (word q m.val) =
      (uniformWord n).map (fun r => encodeTuple [HashBidMachine.layout q ((m.val+(G r).val)%q) (H r),r]) := by
  constructor
  · exact (HashBidSalt.cost b n _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (eval_cost b q h g))))
  · exact uniform_law b q n hn hq hw h g H G m hh hg
