import Definitions.Def_Foundations_FSIndexedSplice
import Definitions.Def_Foundations_FSClockedReplay

/-! # Clocked fork controller on fixed-width Fiat–Shamir challenge vectors
The unary pivot is read from the original pass. The emitted string packs exactly
the challenge function in the forking lemma, with the pivot itself drawn from
the fresh vector. The same program handles every pivot and zero-width challenges. -/
namespace Foundations.FSChallengeSplice
open Cslib SigabaNeo ROM Cslib.Probability
def pack {ℓ r : ℕ} (v : Fin r → BitString ℓ) := (List.ofFn (fun i => List.ofFn (v i))).flatten
theorem cons {ℓ r : ℕ} (v : Fin (r+1) → BitString ℓ) :
    pack v=List.ofFn (v 0)++pack (fun i => v i.succ) := by rw [pack,List.ofFn_succ];rfl
theorem length {ℓ r : ℕ} (v : Fin r → BitString ℓ) : (pack v).length=r*ℓ := by
  induction r with
  | zero => simp [pack]
  | succ r ih => rw [cons,List.length_append,List.length_ofFn,ih];ring
theorem exactSplice {ℓ r : ℕ} (j : Fin r) (a b : Fin r → BitString ℓ) :
    (pack a).take (j.val*ℓ)++(pack b).drop (j.val*ℓ)=pack (Forking.splice j a b) := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · have e : Forking.splice (0 : Fin (r+1)) a b=b := by funext i;simp [Forking.splice]
      simp [e]
    · have eq : (fun i : Fin r => Forking.splice k.succ a b i.succ)=
          Forking.splice k (fun i => a i.succ) (fun i => b i.succ) := by funext i;simp [Forking.splice]
      have first : Forking.splice k.succ a b 0=a 0 := by simp [Forking.splice]
      rw [cons a,cons b,cons (Forking.splice k.succ a b),first,eq]
      simp only [Fin.val_succ,Nat.succ_mul]
      have take := List.take_length_add_append (l₁:=List.ofFn (a 0)) (l₂:=pack (fun i => a i.succ)) (k.val*ℓ)
      have drop := List.drop_length_add_append (l₁:=List.ofFn (b 0)) (l₂:=pack (fun i => b i.succ)) (k.val*ℓ)
      simp only [List.length_ofFn] at take drop
      rw [Nat.add_comm (k.val*ℓ) ℓ,take,drop,List.append_assoc,ih]
theorem run {ℓ r : ℕ} (j : Fin r) (a b : Fin r → BitString ℓ) :
    (FSIndexedSplice.machine r ℓ (r*ℓ)).run (encodeTuple [List.replicate j.val false,pack a,pack b])=
      PMF.pure (pack (Forking.splice j a b)) := by
  rw [FSIndexedSplice.law _ _ _ _ _ _ (by simp) (length a).le (length b).le,List.length_replicate,exactSplice]
end Foundations.FSChallengeSplice
