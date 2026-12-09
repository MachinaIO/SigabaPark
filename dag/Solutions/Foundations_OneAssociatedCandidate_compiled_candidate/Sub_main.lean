import Definitions.Def_Foundations_OneAssociatedCandidate

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP ElGamalM GGMHM
open Foundations.OneAssociatedCandidate

theorem solution (N : ℕ) (r : Entry) (hc : r.c.length ≤ N) (ht : r.t.length ≤ N)
    (hd : r.d.length ≤ N) :
    (machine N).run (cipher r) = PMF.pure (word (signed r)) ∧ (machine N).cost ≤ budget N := by
  exact ⟨OneAssociatedCandidate.law N r hc ht hd,OneAssociatedCandidate.cost N⟩
