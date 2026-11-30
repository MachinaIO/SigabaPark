import Definitions.Def_Foundations_ROM
import Mathlib.Data.ZMod.Basic

/-! # The DH OPRFs of §11.6.3
The field coordinates describe exponent identities, independently of group encodings.
The transcript extraction below uses only input indices and logged group words.
It does not use secret exponents to construct the output list. -/
namespace Foundations.OPRFDHTranscript
open Cslib.Probability.PMF
variable {F : Type} [Field F]

def blind (a r t : F) := a*r+t
def answer (k v : F) := v*k
noncomputable def unblind (k w r t : F) := (w-t*k)/r

/-- With t = 0 this also gives correctness of OPRF1. -/
theorem honest (a k r t : F) (hr : r ≠ 0) :
    unblind k (answer k (blind a r t)) r t = a*k := by
  unfold unblind answer blind
  apply (div_eq_iff hr).mpr
  ring

theorem wrong_reply (a k r t e : F) (hr : r ≠ 0) :
    unblind k (answer k (blind a r t)+e) r t = a*k+e/r := by
  unfold unblind answer blind
  field_simp
  ring

/-- Perfect masking even conditional on the choice of the nonzero blinding exponent. -/
theorem blinded_uniform [Fintype F] (a r : F) :
    (uniformOfFintype F).map (blind a r) = uniformOfFintype F :=
  uniformOfFintype_map_equiv (Equiv.addLeft (a*r))

/-- Conditional on a nonzero sender error, the residual error is a uniformly
random nonzero exponent. Multiplication by the fixed error and inversion of the
blinder are permutations of the units. -/
theorem wrong_error_uniform [Fintype Fˣ] (e : Fˣ) :
    (uniformOfFintype Fˣ).map (fun r => e*r⁻¹) = uniformOfFintype Fˣ :=
  uniformOfFintype_map_equiv ((Equiv.inv Fˣ).trans (Equiv.mulLeft e))

variable {X G : Type} [DecidableEq X] [DecidableEq G]

/-- A simulator numbers distinct inputs as it encounters them, including first appearances
at the second hash port. The chart is the resulting injection into challenge indices. -/
def indexPairs {m : ℕ} (index : X ↪ Fin m) (log : Finset (X × G)) : Finset (Fin m × G) :=
  log.map (Function.Embedding.prodMap index (Function.Embedding.refl G))

theorem correct_pairs {m : ℕ} (index : X ↪ Fin m) (challenges : Fin m → G)
    (secretPower : G → G) (log : Finset (X × G)) :
    ((indexPairs index log).filter (fun z => z.2 = secretPower (challenges z.1))).card =
      (log.filter (fun z => z.2 = secretPower (challenges (index z.1)))).card := by
  classical
  rw [indexPairs,Finset.filter_map,Finset.card_map]
  rfl

/-- Exactly one correct second-hash pair per successful distinct receiver input. -/
theorem extraction {m : ℕ} (index : X ↪ Fin m) (challenges : Fin m → G)
    (secretPower : G → G) (log : Finset (X × G)) (calls : ℕ) :
    calls < ((indexPairs index log).filter (fun z => z.2 = secretPower (challenges z.1))).card ↔
      calls < ((log.filter (fun z => z.2 = secretPower (challenges (index z.1)))).image Prod.fst).card := by
  rw [correct_pairs,Finset.card_image_of_injOn]
  intro a ha b hb hab
  apply Prod.ext hab
  exact (Finset.mem_filter.mp ha).2.trans (by rw [hab]; exact (Finset.mem_filter.mp hb).2.symm)

end Foundations.OPRFDHTranscript
