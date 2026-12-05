import Definitions.Def_Foundations_EncodedPRF
import Definitions.Def_Foundations_GlueP_Bounded

/-! # A clocked 10-star padding encoder for Boneh–Shoup Theorem 6.10, p. 239

Tape zero scans the message while tape 41 keeps its original bits. Each possible
end position appends one marker and at most n-1 zeros. The compiled program,
including every branch in its description, has a uniform polynomial cost.
-/
namespace Foundations.EncodedPRFPadTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM

def zeros (n i : ℕ) := n - 1 - i % n

def finish (n i : ℕ) : Prog 42 := .prim (.snoc 41 true) ⨾ zerosL 41 (zeros n i)

def scan (n : ℕ) : ℕ → ℕ → Prog 42
  | i, 0 => finish n i
  | i, fuel+1 => .ifBlank 0 (finish n i) (.prim (.tail 0) ⨾ scan n (i+1) fuel)

theorem shape (n i f : ℕ) : (scan n i f).LoopFree ∧ (scan n i f).CoinFree := by
  have hf (j : ℕ) : (finish n j).LoopFree ∧ (finish n j).CoinFree :=
    ⟨⟨trivial,lf_zerosL ..⟩, SchnorrM.SchnorrImpl.cf_seq rfl (cf_zerosL ..)⟩
  induction f generalizing i with
  | zero => exact hf i
  | succ f ih =>
    refine ⟨⟨(hf i).1, trivial, (ih (i+1)).1⟩, ?_⟩
    have h₁ := (hf i).2
    have h₂ := (ih (i+1)).2
    simpa only [scan, Prog.CoinFree, Prog.coinFreeB, Bool.true_and, Bool.and_eq_true] using And.intro h₁ h₂

theorem finish_out (n i : ℕ) (s : Store 42) :
    run (finish n i) s 41 = s 41 ++ true :: List.replicate (zeros n i) false := by
  rw [finish, run_seq, run_prim,run_zerosL]; simp [Prim.apply,List.append_assoc]

theorem scan_out (n i f : ℕ) (s : Store 42) (hx : (s 0).length ≤ f) :
    run (scan n i f) s 41 =
      s 41 ++ true :: List.replicate (zeros n (i+(s 0).length)) false := by
  induction f generalizing i s with
  | zero =>
    have hz := Nat.le_zero.mp hx
    simp [scan,finish_out,hz]
  | succ f ih =>
    rw [scan,run_ifBlank]
    cases he : s 0 with
    | nil => simp [finish_out]
    | cons b w =>
      have hw : w.length ≤ f := by simpa [he] using hx
      simp only [List.cons_ne_nil, ↓reduceIte,run_seq,run_prim]
      rw [ih _ _ (by simpa [Prim.apply,he] using hw)]
      simp [Prim.apply,he,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

noncomputable def machine (n L : ℕ) : Machine :=
  boundedM (.prim (.copy 41 0) ⨾ scan n 0 (n*L)) (n*L)

theorem padding_law (n L : ℕ) (hn : 0 < n) (w : List Bool) (hw : w.length ≤ n*L) :
    (machine n L).run w = PMF.pure (EncodedPRF.pad n w) := by
  rw [machine,run_boundedM (.prim (.copy 41 0) ⨾ scan n 0 (n*L)) ⟨trivial,(shape ..).1⟩
    (SchnorrM.SchnorrImpl.cf_seq rfl (shape ..).2), List.take_of_length_le (by omega),
    run_seq,run_prim,scan_out _ _ _ _ (by simpa [Prim.apply,inputStore] using hw)]
  have h₁ := Nat.mod_add_div w.length n
  have h₂ := Nat.mod_lt w.length hn
  have h₃ := Nat.lt_mul_div_succ w.length hn

  unfold EncodedPRF.pad Prog.padW
  rw [Prog.takeD_of_le _ _ (by simp; omega)]
  have he : (n*(w.length/n+1)-1+1)-(w.length+1) = zeros n w.length := by
    simp only [Nat.mul_add,Nat.mul_one,zeros] at *; omega
  simp [Prim.apply,inputStore,List.append_assoc,he]

theorem scan_count (n i f : ℕ) :
    pcount (scan n i f) ≤ (f+1)*(n+5) := by
  have hfin (j : ℕ) : pcount (finish n j) ≤ n+3 := by
    simp [finish,pcount,pcount_zerosL,zeros]; omega
  induction f generalizing i with
  | zero => simpa [scan] using (hfin i).trans (by omega : n+3 ≤ n+5)
  | succ f ih =>
    simp only [scan,pcount]
    have := ih (i+1)
    have := hfin i
    nlinarith

theorem padding_cost (n L : ℕ) : (machine n L).cost ≤
    (KM + 6 * 3^42 * 65 * 241) * (n*L + (n*L+1)*(n+5) + 3)^2 := by
  apply (cost_boundedM_le (.prim (.copy 41 0) ⨾ scan n 0 (n*L)) ⟨trivial,(shape ..).1⟩ (n*L)).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [pcount]
  have := scan_count n 0 (n*L)
  omega

end Foundations.EncodedPRFPadTape
