import Definitions.Def_Foundations_EncodedPRF
import CslibFrontier.Languages.Probabilistic.IdealCipher

/-! # Coupling the HMAC bottom function to a random function (Theorem 8.5)
The adversary may see the entire standard-query function. An ideal-cipher
query exposes a permutation edge. At most two hidden keys per exposed edge
can make the programmed and original replies differ.
-/
namespace Foundations.BottomCipher
open Cslib Cslib.RandomPermutation Foundations.EncodedPRF
variable {K B : Type} [AddCommGroup B] [DecidableEq B]
abbrev Table (K B : Type) := K → Equiv.Perm B
abbrev Coins (K B : Type) := Table K B × (K → B)
abbrev Attack (K B : Type) := (K → B) → Tree (K × PermQuery B) B

def std (P : Table K B) (k : B) (i : K) := P i k + k

def plant (P : Table K B) (F : K → B) (k : B) (i : K) : Equiv.Perm B :=
  (P i).trans (Equiv.swap (P i k) (F i - k))

@[simp] theorem plant_key (P : Table K B) (F : K → B) (k : B) (i : K) :
    plant P F k i k = F i-k := by simp [plant]
@[simp] theorem std_plant (P : Table K B) (F : K → B) (k : B) :
    std (plant P F k) k = F := by funext i; simp [std]

def switch (k : B) : Coins K B ≃ Coins K B :=
  Function.Involutive.toPerm (fun z => (plant z.1 z.2 k,std z.1 k)) (by
    rintro ⟨P,F⟩
    apply Prod.ext
    · funext i
      apply Equiv.ext
      intro x
      simp only [plant,Equiv.trans_apply,Equiv.swap_apply_left,std,add_sub_cancel_right]
      rw [Equiv.swap_comm (F i-k) (P i k),Equiv.swap_apply_self]
    · exact std_plant P F k)

def reply (P : Table K B) (q : K × PermQuery B) := evalPerm (P q.1) q.2

def risk (P : Table K B) (F : K → B) (q : K × PermQuery B) : List B :=
  match q.2 with
  | .forward x => [x,F q.1-P q.1 x]
  | .inverse y => [(P q.1).symm y,F q.1-y]

theorem safe (P : Table K B) (F : K → B) (k : B) (q : K × PermQuery B)
    (ok : k ∉ risk P F q) : reply (plant P F k) q = reply P q := by
  rcases q with ⟨i,x|y⟩
  · simp [risk] at ok
    have h₁ : P i x ≠ P i k := fun h => ok.1 ((P i).injective h).symm
    have h₂ : P i x ≠ F i-k := fun h => ok.2 (by rw [h]; abel)
    exact Equiv.swap_apply_of_ne_of_ne h₁ h₂
  · simp [risk] at ok
    have h₁ : y ≠ P i k := fun h => ok.1 (by simp [h])
    have h₂ : y ≠ F i-k := fun h => ok.2 (by rw [h]; abel)
    change (P i).symm ((Equiv.swap _ _).symm y) = (P i).symm y
    rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

def keys (P : Table K B) (F : K → B) (a : Attack K B) : List B :=
  (transcript (reply P) (a F)).2.flatMap (risk P F)

theorem length_keys (P : Table K B) (F : K → B) (a : Attack K B) :
    (keys P F a).length = 2*(transcript (reply P) (a F)).2.length := by
  unfold keys
  induction (transcript (reply P) (a F)).2 with
  | nil => simp
  | cons q qs ih =>
    have h : (risk P F q).length = 2 := by rcases q with ⟨i,x|y⟩ <;> rfl
    simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons]; omega

theorem trace_safe (P : Table K B) (F : K → B) (k : B) (a : Tree (K × PermQuery B) B)
    (ok : k ∉ (transcript (reply P) a).2.flatMap (risk P F)) :
    (transcript (reply (plant P F k)) a).1 = (transcript (reply P) a).1 := by
  induction a with
  | pure v => rfl
  | liftBind q cont ih =>
    change k ∉ (q :: (transcript (reply P) (cont (reply P q))).2).flatMap _ at ok
    simp only [List.flatMap_cons,List.mem_append,not_or] at ok
    change (transcript _ (cont (reply (plant P F k) q))).1 = _
    rw [safe P F k q ok.1]
    exact ih _ ok.2

end Foundations.BottomCipher
