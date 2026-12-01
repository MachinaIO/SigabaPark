import Definitions.Def_Foundations_TripleIdealCipherAdaptiveAtoms

open Foundations Foundations.PermutationDomains Foundations.TripleIdealCipher
open Foundations.TripleIdealCipher.AdaptiveAtoms Cslib.Probability.PMF
open Foundations.TripleIdealCipher.Alignment Foundations.TripleIdealCipher.PartialMatch Foundations.TripleIdealCipher.Observed

theorem solution {K X : Type} [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X] (ks : Label ↪ K) (S : Equiv.Perm X) (other : Tables K X)
    (ask : Ask (Option K) X) (q : ℕ) (base : Labels Label X) :
    let t := log ask (tables ks S other base) q
    let R := records ks S t
    let h := ∑ i, (R i).card
    let atom (p : Labels Label X) := log ask (tables ks S other p) q = t
    let den := (Nat.card (Labels Label X):ℝ)
    ¬threePath R → (1-2*(h:ℝ)^2/Fintype.card X)*
      ((Nat.card {p // atom p}:ℝ)/den) ≤
      (Nat.card {p : Labels Label X // atom (fun i => edge p i (rotate i))}:ℝ)/den := by
  exact AdaptiveAtoms.compare_atom ks S other ask q base
