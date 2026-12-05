import Definitions.Def_Foundations_OneAssociatedTotalCandidate

open Foundations SigabaNeo GGMHM
open OneAssociatedCandidate (W)
open OneAssociatedTotalCandidate

theorem solution :
    ∃ K : ℕ,K=(KM+6*3^42*65*241)*1024^2 ∧ ∀ (N : ℕ) (q : W),q.length≤N →
      (OneAssociatedTotalCandidate.machine N).run q=PMF.pure (OneAssociatedWire.candidate q) ∧
      (OneAssociatedTotalCandidate.machine N).cost≤K*(N+1)^8 := by
  obtain ⟨K,e,h⟩ := OneAssociatedTotalCandidate.polynomial
  exact ⟨K,e,fun N q hq => ⟨OneAssociatedTotalCandidate.law N q hq,h N⟩⟩
