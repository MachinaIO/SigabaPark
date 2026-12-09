import Definitions.Def_Foundations_RSAFDHRangeROM
import Definitions.Def_Foundations_RSARevealBounded

/-! # The word-valued RSA-FDH signing game
For fixed adversary coins a strategy reads a fixed-width random-function
table and adaptively requests signatures. The public driver translates RSA
images into hash words before each decision. The secret restricted root
table appears only in the honest challenger. -/
namespace Foundations.RSAFDHWordDriver
open Cslib RSAFDHRangeROM RSARevealRange RSARevealExperiment RevealInversion
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

noncomputable def word (w : ℕ) (hb : 2^w<n) (x : ZMod n) : BitString w :=
  if h : x ∈ interval (2^w) hb then (BitString.equivFin w).symm (rank w hb ⟨x,h⟩)
  else fun _ => false

noncomputable def driver (w : ℕ) (hb : 2^w<n) (A : Strategy I (ZMod n) (BitString w)) :
    Strategy I (ZMod n) (ZMod n) := fun ys => A (word w hb ∘ ys)

theorem word_law (w e : ℕ) (hb : 2^w<n) (perm : Function.Bijective (fun x : ZMod n => x^e))
    (xs : Roots I e (interval (2^w) hb)) (i : I) :
    word w hb ((xs.val i)^e) = table w e hb perm xs i := by
  rw [word,dif_pos (xs.property i)]
  rfl

theorem driver_run (w : ℕ) (hb : 2^w<n) (A : Strategy I (ZMod n) (BitString w))
    (ys : I → ZMod n) (reply : I → Option (ZMod n)) (t : ℕ) (l : Transcript I (ZMod n)) :
    run (driver w hb A) ys reply t l = run A (word w hb ∘ ys) reply t l := by
  induction t generalizing l with
  | zero => rfl
  | succ t ih =>
    simp only [run,driver]
    cases A (word w hb ∘ ys) l with
    | inr => rfl
    | inl i => cases reply i <;> simp [ih,driver]

noncomputable def forge (w e : ℕ) (hb : 2^w<n) (perm : Function.Bijective (fun x : ZMod n => x^e))
    (A : Strategy I (ZMod n) (BitString w)) (t : ℕ) (hash : I → BitString w) : Option I := do
  let roots := (table w e hb perm).symm hash
  let ((i,x),log) ← run A hash (fun j => some (roots.val j)) t []
  if i ∈ log.map Prod.fst then none else
    if x^e = ((rank w hb).symm (BitString.equivFin w (hash i))).val then some i else none

theorem forge_law (w e : ℕ) (hb : 2^w<n) (perm : Function.Bijective (fun x : ZMod n => x^e))
    (A : Strategy I (ZMod n) (BitString w)) (t : ℕ) (xs : Roots I e (interval (2^w) hb)) :
    forge w e hb perm A t (table w e hb perm xs) = real (·^e) (driver w hb A) t xs.val := by
  classical
  unfold forge real
  rw [Equiv.symm_apply_apply,driver_run]
  have eq : word w hb ∘ ((·^e) ∘ xs.val) = table w e hb perm xs := funext (fun i => word_law w e hb perm xs i)
  rw [eq]
  have decode (i : I) : ((rank w hb).symm (BitString.equivFin w (table w e hb perm xs i))).val =
      (xs.val i)^e := by
    rw [← word_law,word,dif_pos (xs.property i),Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  simp only [decode]
end Foundations.RSAFDHWordDriver
