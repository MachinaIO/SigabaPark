import Definitions.Def_Foundations_FiatShamirROMBallot
import Definitions.Def_Foundations_Impl_Schnorr

/-! # XOR shares for Fiat–Shamir encrypted-bit ballots
The challenge group is the product of ℓ copies of the field with two elements.
Its tape encoding covers all ℓ-bit random-oracle outputs. Its scalar image is the
little-endian integer in the Schnorr verification equation. -/
namespace Foundations.FiatShamirROMVoteBits
open SigabaNeo Cslib ROM
abbrev Shares (n : ℕ) := Fin n → ZMod 2

def word (n : ℕ) : Shares n ↪ Word where
  toFun c := List.ofFn fun i => decide (c i ≠ 0)
  inj' := by
    intro a b hab
    funext i
    have eq := congrFun (List.ofFn_injective hab) i
    have binary : ∀ x y : ZMod 2, decide (x ≠ 0) = decide (y ≠ 0) → x=y := by decide
    exact binary _ _ eq

theorem covers (n : ℕ) (w : Word) (len : w.length=n) : ∃ c : Shares n, word n c = w := by
  subst n
  refine ⟨fun i => if w[i] then 1 else 0,?_⟩
  change List.ofFn (fun i : Fin w.length => decide ((if w[i] then (1 : ZMod 2) else 0) ≠ 0)) = w
  have eq (i : Fin w.length) : decide ((if w[i] then (1 : ZMod 2) else 0) ≠ 0) = w[i] := by
    cases hi : w[i] <;> decide
  simp only [eq]
  exact List.ofFn_get w

def scalar (n q : ℕ) [NeZero q] (size : 2^n ≤ q) : Shares n ↪ ZMod q where
  toFun c := Schnorr.cval (word n c)
  inj' := by
    intro a b eq
    have len (c : Shares n) : (word n c).length = n := List.length_ofFn
    have bound (c : Shares n) : Schnorr.cval (word n c) < q := by
      have := Schnorr.cval_lt (word n c); rw [len] at this; omega
    have v := congrArg ZMod.val eq
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (bound _)] at v
    exact (word n).injective (Schnorr.cval_inj _ _ ((len a).trans (len b).symm) v)

end Foundations.FiatShamirROMVoteBits

namespace Foundations.FiatShamirROMVoteBits
open ElGamalStatementSigma
open scoped BigOperators
/-- Decrypting the coordinatewise aggregate of well-formed ballots gives precisely the
group element encoding the number of yes votes (§20.3.1). -/
theorem tally {q n : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (sk : ZMod q) (v e : Fin n → G) (r : Fin n → ZMod q) (vote : Fin n → Bool)
    (valid : ∀ i, opens g (r i) (if vote i then g else 0) (sk • g,v i,e i)) :
    (∑ i, e i) - sk • (∑ i, v i) = (∑ i, (vote i).toNat) • g := by
  have h (i : Fin n) : e i - sk • v i = (vote i).toNat • g := by
    obtain ⟨hv,he⟩ := valid i
    change r i • g = v i at hv
    change r i • (sk • g) + _ = e i at he
    rw [← he,← hv,smul_comm (r i) sk]
    cases h : vote i <;> simp [h]
  rw [Finset.smul_sum,← Finset.sum_sub_distrib]
  simp only [h]
  rw [Finset.sum_smul]
end Foundations.FiatShamirROMVoteBits
