import Definitions.Def_Foundations_SAEPRecoverRSA
import Definitions.Def_Foundations_RSATDF_GenIter

/-! # Canonical RSA recovery from two observed low-order bit strings
The decoder uses the public modulus, multiplier and seed width. The
interval is determined by the modulus, so it also covers preimages
outside the padded domain. The success estimate counts exceptional
multipliers even when the observed blocks depend on the multiplier. -/
namespace Foundations.SAEPTwoBlocks
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM SAEPPlusRSA SAEPAffineRecovery SAEPRecoverRSA

def bound (N k : ℕ) := (N-1)/2^k+1

theorem recover {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (a : ZMod (p*q)) (good : a∉exceptional (p*q) (bound (p*q) k))
    (x y : ℕ) (hx : x<p*q) (hy : y<p*q) (rel : (y : ZMod (p*q))=a*x) :
    decode (p*q) (bound (p*q) k) k a (x%2^k) (y%2^k)=some (x:ℤ) := by
  let B := bound (p*q) k
  have high (z : ℕ) (hz : z<p*q) : z/2^k<B :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : z≤p*q-1))
  let u : Fin B := ⟨x/2^k,high x hx⟩
  let v : Fin B := ⟨y/2^k,high y hy⟩
  have split (z : ℕ) : ((z%2^k : ℕ) : ZMod (p*q))+2^k*(z/2^k : ℕ)=z := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun j : ℕ => (j : ZMod (p*q))) (Nat.mod_add_div z (2^k))
  have eq : ((y%2^k : ℕ) : ZMod (p*q))+2^k*v.val=
      a*(((x%2^k : ℕ) : ZMod (p*q))+2^k*u.val) := by
    change _+_*(y/2^k : ℕ)=a*(_+_*(x/2^k : ℕ));rw [split,split,rel]
  rw [rsa_recovery hp hq B k bp bq a good unit _ _ u v eq]
  congr 1
  exact_mod_cast Nat.mod_add_div x (2^k)

theorem low_word (high low : Word) :
    number (high++low)%2^low.length = number low := by
  have small : number low<2^low.length := by simpa [number] using val_lt low.reverse
  simp only [number,List.reverse_append,RSATDF.Gen.val_append',List.length_reverse]
  rw [Nat.add_mul_mod_self_left];exact Nat.mod_eq_of_lt small

noncomputable def failure (N k x : ℕ) [NeZero N] : Set (ZMod N) :=
  {a | decode N (bound N k) k a (x%2^k) ((a*x).val%2^k)≠some (x:ℤ)}

theorem failure_probability {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (x : ℕ) (hx : x<p*q) :
    ((Probability.PMF.uniformOfFintype (ZMod (p*q))).toOuterMeasure (failure (p*q) k x)).toReal ≤
      ((2*bound (p*q) k-1:ℕ):ℝ)^2/(p*q:ℕ) := by
  apply le_trans _ (probability (p*q) (bound (p*q) k))
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
  apply MeasureTheory.OuterMeasure.mono
  intro a fail
  by_contra good
  exact fail (recover hp hq k bp bq unit a good x (a*(x:ZMod (p*q))).val hx
    (ZMod.val_lt _) (ZMod.natCast_zmod_val _))

end Foundations.SAEPTwoBlocks
