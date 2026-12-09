import Definitions.Def_Foundations_ThresholdElGamalFullCPA

open Foundations.ThresholdElGamalFull Cslib Cslib.Crypto.Protocols.SecretSharing

theorem Foundations.ThresholdElGamalFull.adaptive_cpa_reduction {q N : ℕ} [Fact q.Prime] {G Msg Ct Key : Type} [CommGroup G]
    (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (c : Cipher G Msg Ct Key) (g : G) (hg : g^q=1) (A : Adversary L q G Msg Ct) :
    ∃ B : G → ProbOracleComp (fun _ : Msg × Msg => G × Ct) Bool, ∀ b,
      thresholdGame p L c g A b = ordinaryGame (q := q) c g B b := by
  sorry
