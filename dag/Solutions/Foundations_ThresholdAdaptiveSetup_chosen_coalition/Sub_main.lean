import Definitions.Def_Foundations_ThresholdAdaptiveSetup

open Foundations.ThresholdAdaptiveSetup Foundations.ThresholdElGamalFull Foundations.ThresholdGSReduction Cslib Cslib.Crypto.Protocols.SecretSharing

theorem solution {q N : ℕ} [Fact q.Prime] {G M C K S D : Type} [CommGroup G] [DecidableEq D]
    (p : Shamir.Params (ZMod q) (Fin N)) (setup : ProbComp S) (L : S → Finset (Fin N))
    (hL : ∀ s, (L s).card=p.threshold) (c : Cipher G M C K) (g : G) (hg : ∀ v : G, v^q=1)
    (tag : G → D → G) (A : (s : S) → Adversary (L s) q G M C) (A' : (s : S) → Adv q (L s) G M C D) :
    (∀ b, ordinaryGame (q := q) c g (elgamal p setup L c g A) b =
      (ProbComp.eval setup).bind (fun s => thresholdGame p (L s) c g (A s) b)) ∧
    (∀ b, ordinary (q := q) c tag (validTag (q := q) g tag) g (gs p setup L g A') b =
      (ProbComp.eval setup).bind (fun s => threshold p (L s) c tag (validTag (q := q) g tag) g (A' s) b)) := by
  exact ⟨elgamal_law p setup L c g hL (hg g) A,gs_law p setup L c g tag _ hL hg A'⟩
