import Definitions.Def_Foundations_Signature
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Signing a randomized digest (Boneh–Shoup §13.2, Theorem 13.2)

The salt is part of the signed message. A successful new-message forgery
either contains a fresh base-signature input or collides with an earlier
message at that earlier signing query's own salt. The counting lemma applies
to the complete adaptive transcript, padding unused signing slots by none. -/
namespace Foundations.RandomizedDigestSign
open SigabaNeo Cslib
abbrev W := List Bool

def input (H : W → W → W) (salt m : W) := encodeTuple [salt,H salt m]

noncomputable def sign (p : Signature.Params) (s : Impl Signature.sig) (H : W → W → W)
    (k : ℕ) (sk m : W) : PMF (W × W) :=
  (uniformWord k).bind fun salt => (Signature.sign p s sk (input H salt m)).map (·,salt)

noncomputable def verify (p : Signature.Params) (s : Impl Signature.sig) (H : W → W → W)
    (pk m : W) (sig : W × W) := Signature.verify p s pk (input H sig.2 m) sig.1

theorem correctness (p : Signature.Params) (s : Impl Signature.sig) (H : W → W → W)
    (k : ℕ) (sk pk m : W) (hc : ∀ salt ∈ (uniformWord k).support,
      Signature.verifyLaw p s pk sk (input H salt m) = PMF.pure [true]) :
    (sign p s H k sk m).bind (verify p s H pk m) = PMF.pure [true] := by
  rw [sign,PMF.bind_bind]
  calc _ = (uniformWord k).bind (fun _ => PMF.pure [true]) := by
             apply Probability.PMF.bind_congr_on_support
             intro salt hs
             rw [PMF.bind_map]
             exact hc salt hs
       _ = _ := PMF.bind_const _ _

def collision (H : W → W → W) (salt m : W) (row : Option (W × W)) :=
  ∃ old, row = some (old,salt) ∧ old ≠ m ∧ H salt old = H salt m

def fresh {Q : ℕ} (H : W → W → W) (salt m : W) (rows : Fin Q → Option (W × W)) :=
  ∀ i old r, rows i = some (old,r) → input H r old ≠ input H salt m

theorem split {Q : ℕ} (H : W → W → W) (salt m : W) (rows : Fin Q → Option (W × W))
    (hm : ∀ i old r, rows i = some (old,r) → old ≠ m) :
    fresh H salt m rows ∨ ∃ i, collision H salt m (rows i) := by
  classical
  by_cases hf : fresh H salt m rows
  · exact Or.inl hf
  · unfold fresh at hf
    push_neg at hf
    obtain ⟨i,old,r,hr,he⟩ := hf
    have eq := encodeTuple_injective he
    change [r,H r old] = [salt,H salt m] at eq
    simp only [List.cons.injEq,and_true] at eq
    obtain ⟨rfl,hhash⟩ := eq
    exact Or.inr ⟨i,old,hr,hm i old _ hr,hhash⟩

end Foundations.RandomizedDigestSign
