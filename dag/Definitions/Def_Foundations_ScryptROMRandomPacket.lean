import Definitions.Def_Foundations_ScryptROMExactPacket
import CslibFrontier.Probability.PMF

/-! # Randomized one-packet lower bound for worst-case oracle success
If every oracle is evaluated correctly with probability at least p over
private randomness, expected cumulative memory is at least (2p−1) n d².
The two oracles for address v differ only at v, so their success indicators
can both be one only if the packet includes v. -/
namespace Foundations.ScryptROMExactPacket
open ScryptParallelROM Cslib.Probability.PMF
variable {R : Type} [Fintype R]

noncomputable def success {n d : ℕ} (μ : PMF R) (A : R → Batch n) (h : Word n → Word n) : ℝ :=
  ∑ r, (μ r).toReal * (if (A r).eval h = scrypt h 0 d then 1 else 0)

theorem random_memory (n d : ℕ) (hd : 0<d) (room : d^2*(d+1)<2^n)
    (μ : PMF R) (A : R → Batch n) (p : ℝ) (hw : ∀ h, p≤success (d:=d) μ A h) :
    (2*p-1)*n*d^2 ≤ ∑ r, (μ r).toReal*(A r).memory := by
  classical
  let addr := fun j : Fin (d^2) => BitVec.ofNat n ((j.val+1)*(d+1))
  have val (j : Fin (d^2)) : (addr j).toNat=(j.val+1)*(d+1) := by
    have small := lt_of_le_of_lt (Nat.mul_le_mul_right (d+1) j.isLt) room
    simp [addr,Nat.mod_eq_of_lt small]
  have inj : Function.Injective addr := by
    intro i j e
    have eq := congrArg BitVec.toNat e
    rw [val,val] at eq
    exact Fin.ext (by simpa using eq)
  let hits := fun (r : R) (j : Fin (d^2)) => addr j ∈ Finset.image (A r).query Finset.univ
  let mark := fun (r : R) (j : Fin (d^2)) => if hits r j then (1:ℝ) else 0
  have one (j : Fin (d^2)) : 2*p-1 ≤ ∑ r, (μ r).toReal*mark r j := by
    let v := addr j
    have nv : v≠0 := fun e => by have he := val j; change v.toNat=_ at he; rw [e] at he; simp at he
    have ix : v.toNat%(d+1)=0 := by simp [v,val]
    let C := fun _ : Word n => v
    let T := toggle v
    have pair : success (d:=d) μ A C+success (d:=d) μ A T ≤ 1+∑ r, (μ r).toReal*mark r j := by
      rw [← sum_toReal μ,← Finset.sum_add_distrib]
      unfold success
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro r _
      rw [← mul_add,← mul_one_add]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      by_cases hit : hits r j
      · simp only [mark,if_pos hit]; split_ifs <;> norm_num
      · have agree : (A r).eval C = (A r).eval T := by
          unfold Batch.eval; congr 1; funext i
          have miss : (A r).query i≠v := fun e => hit (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
          simp [T,C,toggle,miss]
        simp only [mark,if_neg hit,add_zero]
        change (if _ = scrypt C 0 d then (1:ℝ) else 0) + _ ≤ _
        rw [show scrypt C 0 d=v from constant v d hd,show scrypt T 0 d=0 from cycle v d nv ix,agree]
        split_ifs <;> norm_num <;> grind
    linarith [hw C,hw T]
  have count (r : R) : ∑ j, mark r j ≤ ((A r).width:ℝ) := by
    simp only [mark,Finset.sum_boole]
    exact_mod_cast (Finset.card_le_card_of_injOn addr (s:=Finset.univ.filter (hits r))
      (t:=Finset.image (A r).query Finset.univ)
      (fun _ h => (Finset.mem_filter.mp h).2) inj.injOn).trans
      (Finset.card_image_le.trans (by simp))
  have avg := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => one j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at avg
  rw [Finset.sum_comm] at avg
  calc
    (2*p-1)*n*d^2 = (d^2*(2*p-1))*n := by ring
    _ ≤ (∑ r, ∑ j, (μ r).toReal*mark r j)*n := mul_le_mul_of_nonneg_right avg (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r _
      rw [← Finset.mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply (mul_le_mul_of_nonneg_right (count r) (by positivity)).trans
      unfold Batch.memory
      push_cast; nlinarith
end Foundations.ScryptROMExactPacket
