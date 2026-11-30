import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_RSARevealExperiment
import Definitions.Def_Foundations_RSARevealRange
import CslibFrontier.Foundations.Data.BitString.Binary

/-! # Encoding the RSA-FDH hash range

Boneh–Shoup Theorems 13.4 and 13.7. Interpret a w-bit ROM answer as its
little-endian integer plus one. For w=2(ℓ−1) this is precisely the book's
interval from one through 2^(2ℓ−2). Composing the RSA permutation with this
encoding relates the lazy public ROM to the restricted repeated-RSA root tables.
The tables are challenger distributions. -/

namespace Foundations.RSAFDHRangeROM
open Cslib RSARevealRange RSARevealExperiment

variable {n : ℕ} [NeZero n]

def rank (w : ℕ) (lt : 2^w < n) : interval (2^w) lt ≃ Fin (2^w) where
  toFun x := ⟨x.val.val-1,by
    obtain ⟨hp,hl⟩ := (membership _ lt _).mp x.property
    omega⟩
  invFun i := ⟨((i.val+1 : ℕ) : ZMod n), by
    apply (membership _ lt _).mpr
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega⟩
  left_inv x := by
    apply Subtype.ext
    have pos := ((membership _ lt _).mp x.property).1
    change ((x.val.val-1+1 : ℕ) : ZMod n) = x.val
    rw [Nat.sub_add_cancel (by omega),ZMod.natCast_zmod_val]
  right_inv i := by
    apply Fin.ext
    change (((i.val+1 : ℕ) : ZMod n).val)-1=i.val
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

noncomputable def table {I : Type} [Fintype I] [DecidableEq I] (w e : ℕ) (lt : 2^w<n)
    (permutation : Function.Bijective (fun x : ZMod n => x^e)) :
    Roots I e (interval (2^w) lt) ≃ (I → BitString w) :=
  (toImages _ _ permutation).trans (Equiv.arrowCongr (Equiv.refl I)
    ((rank w lt).trans (BitString.equivFin w).symm))

instance populated {I : Type} (w e : ℕ) (lt : 2^w<n) :
    Nonempty (Roots I e (interval (2^w) lt)) := by
  refine ⟨⟨fun _ => 1,fun _ => ?_⟩⟩
  rw [one_pow,membership]
  have pos : 0 < 2^w := by positivity
  rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1<n by omega)]
  omega

end Foundations.RSAFDHRangeROM
