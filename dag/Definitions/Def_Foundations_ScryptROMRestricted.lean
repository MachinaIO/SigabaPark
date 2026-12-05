import Definitions.Def_Foundations_ScryptROMOrbitBound

/-! # One-query lower bound in the small-difficulty regime
Figure 18.6 permits a self-index into the pool on each of two chain words.
Even when the oracle domain exceeds a quartic in the difficulty, a single
query at input zero attains inverse-quadratic success. -/
namespace Foundations.ScryptROMOrbit
open Cslib.Probability.PMF ScryptParallelROM

theorem residue (n t r : ℕ) (ht : 0<t) (hr : r<t) (hsize : t≤2^n) :
    1/(2*(t:ℝ)) ≤ chance (uniformOfFintype (Word n)) {v | v.toNat%t=r} := by
  classical
  let s := Finset.univ.filter (fun v : Word n => v.toNat%t=r)
  let N := 2^n
  have lower (j : Fin (N/t)) : t*j.val+r<N := by
    have le := Nat.mul_le_mul_left t j.isLt
    have fit : t*(N/t)≤N := Nat.mul_div_le N t
    calc t*j.val+r < t*(j.val+1) := by rw [Nat.mul_succ];omega
         _ ≤ t*(N/t) := Nat.mul_le_mul_left _ j.isLt
         _ ≤ N := fit
  let embed (j : Fin (N/t)) : s := ⟨BitVec.ofNat n (t*j.val+r),by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lower j),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]⟩
  have inj : Function.Injective embed := by
    intro i j eq
    have e := congrArg (fun z : s => z.val.toNat) eq
    change (BitVec.ofNat n (t*i.val+r)).toNat = (BitVec.ofNat n (t*j.val+r)).toNat at e
    simp only [BitVec.toNat_ofNat] at e
    change (t*i.val+r)%N=(t*j.val+r)%N at e
    rw [Nat.mod_eq_of_lt (lower i),Nat.mod_eq_of_lt (lower j)] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left ht (Nat.add_right_cancel e))
  have count : N/t ≤ s.card := by simpa using Fintype.card_le_of_injective embed inj
  have card : Fintype.card (Word n) = N :=
    (Fintype.card_congr (⟨BitVec.toFin,BitVec.ofFin,by intro z; simp,by intro z; simp⟩ : Word n ≃ Fin N)).trans (Fintype.card_fin _)
  have pos : 0<N/t := Nat.div_pos hsize ht
  have m := Nat.mod_lt N ht
  have div := Nat.mod_add_div N t
  have tq := Nat.mul_le_mul_left t pos
  have size : N ≤ 2*t*s.card := calc
    N ≤ 2*t*(N/t) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ count
  rw [chance,toOuterMeasure_uniformOfFintype_toReal,card]
  change 1/(2*(t:ℝ)) ≤ (s.card:ℝ)/N
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0<N by dsimp [N];positivity))).mpr
  exact_mod_cast (by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using size : 1*N ≤ s.card*(2*t))

theorem restricted (n d : ℕ) (hd : 2≤d)
    (room : 8*(d.choose 2+d)*(d+1)^2 ≤ 2^n) :
    1/(8*((d:ℝ)+1)^2) ≤
      chance (uniformOfFintype (Word n → Word n)) {h | (oneQuery n).eval h = scrypt h 0 d} ∧
      (oneQuery n).memory = n := by
  refine ⟨?_,by simp [oneQuery,Batch.memory]⟩
  let t := d+1
  have ht : 0<t := by dsimp [t]; omega
  have e : 1 ≤ d.choose 2+d := by omega
  have hsize : t≤2^n := by
    apply le_trans _ room
    change t ≤ 8*(d.choose 2+d)*t^2
    nlinarith [Nat.le_self_pow (by decide : 2≠0) t,Nat.mul_le_mul_right (t^2) e]
  have a := residue n t 1 ht (by dsimp [t];omega) hsize
  have b := residue n t d ht (by dsimp [t];omega) hsize
  have posT : 0<(t:ℝ) := by exact_mod_cast ht
  have prod := mul_le_mul a b (by positivity) ENNReal.toReal_nonneg
  have prob := success n d hd
  change _ ≤ chance _ _ + ((d.choose 2+d:ℕ):ℝ)/(2:ℝ)^n at prob
  have loss : ((d.choose 2+d:ℕ):ℝ)/(2:ℝ)^n ≤ 1/(8*(t:ℝ)^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have r : 8*((d.choose 2+d:ℕ):ℝ)*(t:ℝ)^2 ≤ (2:ℝ)^n := by exact_mod_cast room
    linarith
  have twice : 1/(2*(t:ℝ))*(1/(2*(t:ℝ))) = 2*(1/(8*(t:ℝ)^2)) := by ring
  rw [twice] at prod
  have cast_t : (t:ℝ) = (d:ℝ)+1 := by simp [t]
  rw [← cast_t]
  linarith

/-- The difficulty equals the word width along this family. For every n ≥ 64
the exact formula gives inverse-polynomial success at memory n. -/
theorem linear_difficulty (n : ℕ) (hn : 64≤n) :
    1/(8*((n:ℝ)+1)^2) ≤
      chance (uniformOfFintype (Word n → Word n)) {h | (oneQuery n).eval h = scrypt h 0 n} ∧
      (oneQuery n).memory = n := by
  have exponential : ∀ m : ℕ, 64≤m → 8*(m+1)^4 ≤ 2^m := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      have step : 8*(m+1+1)^4 ≤ 2*(8*(m+1)^4) := by
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
        ring_nf
        omega
      exact step.trans (by omega)
  apply restricted n n (by omega)
  apply le_trans _ (exponential n hn)
  have bound : n.choose 2+n ≤ (n+1)^2 := by
    rw [Nat.choose_two_right]
    have := Nat.div_le_self (n*(n-1)) 2
    nlinarith [Nat.mul_le_mul_left n (Nat.sub_le n 1)]
  calc _ ≤ 8*(n+1)^2*(n+1)^2 := by gcongr
       _ = _ := by ring

end Foundations.ScryptROMOrbit
