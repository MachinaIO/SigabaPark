import Definitions.Def_Foundations_HashBid
import Definitions.Def_Foundations_AdditivePad_Machines
import Definitions.Def_Foundations_Impl_GenericThresholdSig_KeyLoop

/-! # A tape machine for the public bid update in §8.12
The first commitment field on tape is its encoded residue. The second is
the public hash digest. Only the residue is rewritten. -/
namespace Foundations.HashBidMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open Foundations.GenericThresholdSig.KeyLoop Foundations.AdditivePad Foundations.GlueP Foundations.GGMHM
def layout (q : ℕ) (x : ℕ) (digest : List Bool) := encodeTuple [word q x,digest]

noncomputable def increment (q bound : ℕ) :=
  Carry.onFirst ((prepend (word q 1) (width q)).andThenLin (machine q false)) (2*(width q+bound)+2)

theorem apply_increment {q : ℕ} (hq : 1<q) (bound : ℕ) (x : ℕ) (hx : x<q)
    (digest : List Bool) (hd : digest.length ≤ bound) :
    (increment q bound).run (layout q x digest) = PMF.pure (layout q ((1+x)%q) digest) := by
  have len (n : ℕ) : (word q n).length = width q := by simp [word]
  simp only [increment,layout,encodeTuple_cons,encodeTuple_nil]
  rw [Carry.run_onFirst,Machine.run_andThenLin,run_prepend _ _ _ (by simp [len]),PMF.pure_bind,
    run_machine _ (by omega) false 1 x hq hx,PMF.pure_map]
  · simp [multiplier,Nat.mod_eq_of_lt hq]
  · simp [length_frame,len]; omega

def costs (q b : ℕ) :=
  Carry.onFirstFactor (2*(width q+b)+2) *
    (500000*((KM+6*3^42*65*241)*(width q+3*width q+6)^2) *
      ((8018*20^4+1038*3^42*63000^2)*(width q+1)^4))

theorem cost (q b : ℕ) : (increment q b).cost ≤ costs q b := by
  have hp : (prepend (word q 1) (width q)).cost ≤
      (KM+6*3^42*65*241)*(width q + 3*width q+6)^2 := by
    apply (cost_boundedM_le _ (lf _ _) _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [putPrefix,pcount,pcount_putW,pcount_mvL,word]; omega
  exact (Carry.cost_onFirst_le _ _).trans (Nat.mul_le_mul_left _ <|
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (AdditivePad.cost q false)))
end Foundations.HashBidMachine
