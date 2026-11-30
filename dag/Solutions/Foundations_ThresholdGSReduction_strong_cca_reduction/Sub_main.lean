import Definitions.Def_Foundations_ThresholdGSReduction

open Foundations.ThresholdGSReduction Foundations.ThresholdElGamalFull Cslib Cslib.Crypto.Protocols.SecretSharing

theorem solution {q N : ℕ} [Fact q.Prime] {G M C K D : Type} [CommGroup G] [DecidableEq D]
    (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (c : Cipher G M C K) (tag : G → D → G) (valid : CT G C → D → Bool) (g : G) (hg : ∀ v : G, v^q=1)
    (A : Adv q L G M C D) : ∃ B : G → ProbOracleComp (Repl (M := M) (D := D) G C (Option G)) Bool,
      ∀ b, ordinary (q := q) c tag valid g B b = threshold p L c tag valid g A b := by
  exact ⟨Foundations.ThresholdGSReduction.reduction p L g A,reduction_law p L hL c tag valid g hg A⟩
