import Definitions.Def_Foundations_ThresholdGSReduction

/-! Setup for Exercise 22.8 and Theorem 22.7. The adversary can sample a
corruption set before key generation and retain correlated private state.
Moving this independent setup draw through ordinary key generation yields
one reduction serving both challenge bits. -/
namespace Foundations.ThresholdAdaptiveSetup
open Cslib Cslib.Crypto.Protocols.SecretSharing Foundations.ThresholdElGamalFull
variable {q N : ℕ} [Fact q.Prime] {G M C K S D : Type} [CommGroup G]
variable (p : Shamir.Params (ZMod q) (Fin N)) (setup : ProbComp S) (L : S → Finset (Fin N))
variable (c : Cipher G M C K) (g : G)

noncomputable def elgamal (A : (s : S) → Adversary (L s) q G M C) (pk : G) :
    ProbOracleComp (fun _ : M × M => G × C) Bool := do
  let s ← ProbOracleComp.sample setup
  reduction p (L s) c g (A s) pk

theorem elgamal_law (hL : ∀ s, (L s).card=p.threshold) (hg : g^q=1)
    (A : (s : S) → Adversary (L s) q G M C) (b : Bool) :
    ordinaryGame (q := q) c g (elgamal p setup L c g A) b =
      (ProbComp.eval setup).bind (fun s => thresholdGame p (L s) c g (A s) b) := by
  simp_rw [← game_eq p _ (hL _) c g hg]
  unfold ordinaryGame elgamal
  simp only [ProbOracleComp.run_bind,ProbOracleComp.run_sample,ProbComp.eval_bind]
  exact PMF.bind_comm .. 

open ThresholdGSReduction in
noncomputable def gs (A : (s : S) → Adv q (L s) G M C D) (pk : G) :
    ProbOracleComp (Repl (M := M) (D := D) G C (Option G)) Bool := do
  let s ← ProbOracleComp.sample setup
  ThresholdGSReduction.reduction p (L s) g (A s) pk

open ThresholdGSReduction in
theorem gs_law [DecidableEq D] (tag : G → D → G) (valid : CT G C → D → Bool)
    (hL : ∀ s, (L s).card=p.threshold) (hg : ∀ v : G,v^q=1) (A : (s : S) → Adv q (L s) G M C D) (b : Bool) :
    ordinary (q := q) c tag valid g (gs p setup L g A) b =
      (ProbComp.eval setup).bind (fun s => threshold p (L s) c tag valid g (A s) b) := by
  simp_rw [← reduction_law p _ (hL _) c tag valid g hg]
  unfold ordinary gs
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map]
  exact PMF.bind_comm ..

end Foundations.ThresholdAdaptiveSetup
