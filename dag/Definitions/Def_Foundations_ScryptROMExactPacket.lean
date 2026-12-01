import Definitions.Def_Foundations_ScryptParallelROM

/-! # Exact single-packet Scrypt memory lower bound for Figure 18.6
Every nonzero address divisible by d+1 is necessary. Constant and two-cycle
oracles have identical replies away from that address and different outputs at
zero. Counting such addresses gives a positive quadratic-in-difficulty bound for
exact nonadaptive computation when the word domain has sufficient room. -/
namespace Foundations.ScryptROMExactPacket
open ScryptParallelROM

def toggle {n : ℕ} (v x : Word n) : Word n := if x=v then 0 else v

theorem constant {n : ℕ} (v : Word n) (d : ℕ) (hd : 0<d) :
    scrypt (fun _ => v) 0 d = v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold scrypt
  rw [Function.iterate_succ_apply']

theorem cycle {n : ℕ} (v : Word n) (d : ℕ) (hn : v≠0) (index : v.toNat%(d+1)=0) :
    scrypt (toggle v) 0 d = 0 := by
  let h := toggle v
  have h0 : h 0 = v := by simp [h,toggle,Ne.symm hn]
  have hv : h v = 0 := by simp [h,toggle]
  let f := fun y : Word n => h (y ^^^ h^[y.toNat%(d+1)] 0)
  have agree (y : Word n) (hy : y=0 ∨ y=v) : f y = h y := by
    rcases hy with rfl | rfl <;> simp [f,index]
  have closed (j : ℕ) : h^[j] 0=0 ∨ h^[j] 0=v := by
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with a|a
      · exact Or.inr ((congrArg h a).trans h0)
      · exact Or.inl ((congrArg h a).trans hv)
  have eq (j : ℕ) : f^[j] (h^[d] 0) = h^[j+d] 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,agree _ (closed _),Nat.succ_add,Function.iterate_succ_apply']
  have even (j : ℕ) : h^[j+j] 0=0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show j+1+(j+1)=j+j+1+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply',ih,h0,hv]
  exact (eq d).trans (even d)

theorem necessary {n d : ℕ} (A : Batch n) (hd : 0<d)
    (correct : ∀ h, A.eval h=scrypt h 0 d) (v : Word n) (hn : v≠0)
    (index : v.toNat%(d+1)=0) : ∃ i, A.query i=v := by
  by_contra! missing
  have agree : A.eval (fun _ => v) = A.eval (toggle v) := by
    unfold Batch.eval
    congr 1
    funext i; simp [toggle,missing i]
  rw [correct,correct,constant v d hd,cycle v d hn index] at agree
  exact hn agree

theorem exact_memory (n d : ℕ) (hd : 0<d) (room : d^2*(d+1)<2^n) (A : Batch n)
    (correct : ∀ h, A.eval h=scrypt h 0 d) : n*d^2 ≤ A.memory := by
  classical
  let addr := fun j : Fin (d^2) => BitVec.ofNat n ((j.val+1)*(d+1))
  have small (j : Fin (d^2)) : (j.val+1)*(d+1)<2^n :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ j.isLt) room
  have val (j : Fin (d^2)) : (addr j).toNat=(j.val+1)*(d+1) := by
    simp [addr,Nat.mod_eq_of_lt (small j)]
  have present (j : Fin (d^2)) : addr j ∈ Finset.image A.query Finset.univ := by
    obtain ⟨i,hi⟩ := necessary A hd correct (addr j) (fun h => by
      have he := val j; rw [h] at he; simp at he) (by rw [val]; simp)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have count : d^2 ≤ A.width := by
    have h := Finset.card_le_card_of_injOn addr (s:=Finset.univ)
      (t:=Finset.image A.query Finset.univ) (fun j _ => present j) (by
        intro i _ j _ e
        have he := congrArg BitVec.toNat e
        rw [val,val] at he
        exact Fin.ext (by simpa using he))
    simpa using h.trans (Finset.card_image_le)
  exact (Nat.mul_le_mul_left n count).trans (Nat.le_add_left _ _)

end Foundations.ScryptROMExactPacket
