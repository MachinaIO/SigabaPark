import Definitions.Def_Foundations_AssociatedEtMForge

open SigabaNeo Foundations Foundations.AssociatedEtMForge

theorem solution (N : ℕ) (rs : List Entry) (r : Entry) (hc : r.c.length ≤ N) (ht : r.t.length ≤ N)
    (hd : r.d.length ≤ N) (hn : r.nonce.length ≤ N) :
    (machine N).cost ≤ budget N ∧ (machine N).run (word (cipher r)) = PMF.pure (word (signed r)) ∧
      (cipher r ∉ rs.map cipher ↔ signed r ∉ rs.reverse.map signed) := by
  exact ⟨cost N,law N r hc ht hd hn,fresh rs r⟩
