import Definitions.Def_Foundations_BallotTallyScan

open Foundations

open Foundations.BallotTallyScan

theorem solution  {G : Type} [AddCommGroup G] [DecidableEq G] {q n : ℕ}
    [Fact q.Prime] [Module (ZMod q) G] (g : G) (ord : addOrderOf g=q) (small : n<q)
    (sk : ZMod q) (v e : Fin n → G) (r : Fin n → ZMod q) (vote : Fin n → Bool)
    (valid : ∀ i, ElGamalStatementSigma.opens g (r i) (if vote i then g else 0) (sk • g,v i,e i)) :
    let k := ∑ i,(vote i).toNat
    scan g ((∑ i,e i)-sk • (∑ i,v i)) 0 0 n=⟨some k,k,k+1⟩ := by
  classical
  exact BallotTallyScan.costed_tally g ord small sk v e r vote valid
