import Definitions.Def_Foundations_BallotTallyRange

open Foundations

open Foundations.BallotTallyRange

theorem solution {G : Type} [AddCommGroup G] [DecidableEq G] {q n : ℕ} [Fact q.Prime] [Module (ZMod q) G]
    (g : G) (ord : addOrderOf g=q) (small : n<q) (sk : ZMod q)
    (v e : Fin n → G) (r : Fin n → ZMod q) (vote : Fin n → Bool)
    (valid : ∀ i, ElGamalStatementSigma.opens g (r i) (if vote i then g else 0) (sk • g,v i,e i)) :
    recover g ((∑ i,e i)-sk • (∑ i,v i)) n = some (∑ i,(vote i).toNat) := by
  classical
  exact BallotTallyRange.count_votes g ord small sk v e r vote valid
