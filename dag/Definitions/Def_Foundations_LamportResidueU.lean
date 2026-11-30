import Definitions.Def_Foundations_LamportMap

/-!
# Computing a little-endian guess modulo the number of positions

Two unary counters store the residue and its distance to wrap-around.
For bit i, the scanner conditionally advances by 2^i modulo q positions.
Each bit uses fewer than q increments, independently of the coin width.
-/
namespace Foundations.LamportResidueU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Lattices.Algo Cslib
open Foundations.GlueP Foundations.GGMHM

def digits (j : ℕ) := List.replicate j true

def regs (s : Store 42) (q j : ℕ) : Store 42 :=
  Function.update (Function.update s 31 (digits j)) 32 (digits (q-1-j))

def inc (q : ℕ) : Prog 42 :=
  .ifBlank 32 (.prim (.clear 31) ⨾ putW 32 (digits (q-1)))
    (.prim (.snoc 31 true) ⨾ .prim (.tail 32))

theorem run_inc (s : Store 42) (q j : ℕ) (hj : j < q) :
    run (inc q) (regs s q j) = regs s q ((j+1)%q) := by
  by_cases he : j+1 = q
  · have hz : q-1-j=0 := by omega
    simp [inc,regs,digits,hz,he,run_ifBlank,run_seq,run_prim,run_putW,Prim.apply,Function.update_apply]
    funext i
    by_cases h : i = 31 <;> by_cases h' : i = 32 <;> simp_all
  · have hl : j+1 < q := by omega
    have hz : q-1-j = (q-1-(j+1))+1 := by omega
    rw [Nat.mod_eq_of_lt hl]
    simp only [inc,run_ifBlank,regs,Function.update_self,digits,hz,List.replicate_succ,
      List.cons_ne_nil,ite_false,run_seq,run_prim,Prim.apply]
    funext i
    by_cases h : i = 31 <;> by_cases h' : i = 32 <;>
      simp_all [Function.update_apply]
    rw [← List.replicate_succ',List.replicate_succ]

theorem run_many (s : Store 42) (q j a : ℕ) (hj : j < q) :
    run (rep 31 (inc q) a) (regs s q j) = regs s q ((j+a)%q) := by
  induction a generalizing j with
  | zero => simp [rep,run_nop,Nat.mod_eq_of_lt hj]
  | succ a ih =>
    rw [rep,run_seq,run_inc _ _ _ hj,ih _ (Nat.mod_lt _ (by omega))]
    rw [Nat.mod_add_mod]
    rw [show j+1+a = j+(a+1) by omega]

def scan (q : ℕ) : ℕ → ℕ → Prog 42
  | _,0 => Prog.nop 30
  | i,k+1 => (.ifBit 30 (rep 31 (inc q) (2^i % q)) (Prog.nop 30)) ⨾
      .prim (.tail 30) ⨾ scan q (i+1) k

def input (s : Store 42) (w : List Bool) := Function.update s 30 w

theorem run_scan (q : ℕ) (s : Store 42) (bits : List Bool) (i j : ℕ) (hj : j < q) :
    run (scan q i bits.length) (regs (input s bits) q j) =
      regs (input s []) q ((j+2^i * val bits)%q) := by
  induction bits generalizing i j with
  | nil => simp [scan,run_nop,val, Nat.mod_eq_of_lt hj]
  | cons b bs ih =>
    simp only [List.length_cons,scan,run_seq,run_ifBit]
    have hread : regs (input s (b::bs)) q j 30 = b::bs := by simp [regs,input]
    rw [hread]
    have tail (u : ℕ) : run (.prim (.tail 30)) (regs (input s (b::bs)) q u) =
        regs (input s bs) q u := by
      funext z
      by_cases h : z = 30 <;> by_cases h' : z = 31 <;> by_cases h'' : z = 32 <;>
        simp_all [run_prim,Prim.apply,regs,input,Function.update_apply]
    have hp : 0 < q := by omega
    cases b
    · simp [run_nop,tail,ih i.succ j hj,val_cons,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    · simp only [hd,List.headD_cons,ite_true,run_many _ _ _ _ hj]
      rw [tail,ih _ _ (Nat.mod_lt _ hp), Nat.add_mod_mod j, Nat.mod_add_mod]
      simp only [val_cons,Bool.toNat_true,pow_succ]
      rw [show j + 2^i + 2^i*2*val bs = j + 2^i*(1+2*val bs) by ring]

theorem lf_inc (q : ℕ) : (inc q).LoopFree := ⟨⟨trivial,loopFree_putW ..⟩,trivial,trivial⟩

theorem cf_inc (q : ℕ) : (inc q).CoinFree := by
  have h := coinFree_putW (32 : Fin 42) (digits (q-1))
  simpa [inc,Prog.CoinFree,Prog.coinFreeB] using h

theorem inc_count (q : ℕ) : pcount (inc q) ≤ q+6 := by
  simp [inc,pcount,pcount_putW,digits]
  omega

theorem lf_scan (q i k : ℕ) : (scan q i k).LoopFree := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih => exact ⟨⟨lf_rep _ (lf_inc _) _,trivial⟩,trivial,ih _⟩

theorem cf_scan (q i k : ℕ) : (scan q i k).CoinFree := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have h := cf_rep 31 (cf_inc q) (2^i % q)
    simpa [scan,Prog.CoinFree,Prog.coinFreeB,Prog.nop,h,show (scan q (i+1) k).coinFreeB=true from ih _]
      using h

theorem scan_count (q i k : ℕ) (hq : 0 < q) :
    pcount (scan q i k) ≤ k*(q*(q+6)+4)+1 := by
  induction k generalizing i with
  | zero => simp [scan,Prog.nop,pcount]
  | succ k ih =>
    have ha := Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt (2^i) hq)) (inc_count q)
    simp only [scan,pcount,pcount_rep,Prog.nop]
    have hb := ih (i+1)
    nlinarith

/-- Draw the independent position coins and leave their residue on tape 31. -/
def sample (q t : ℕ) : Prog 42 :=
  coinsL 30 37 t ⨾ putW 32 (digits (q-1)) ⨾ scan q 0 t

theorem law_sample (s : Store 42) (q t : ℕ) (hq : 0 < q)
    (h30 : s 30 = []) (h31 : s 31 = []) (h37 : s 37 = []) :
    law (sample q t) s = (NumberKit.expSampler q t).map (regs (input s []) q) := by
  rw [sample,law_seq,law_coinsL (by decide) t _ h37,PMF.bind_map,← PMF.bind_pure_comp,← LamportR.bind_coins]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  have hlen := BitString.length_of_mem_support_uniformList hw
  simp only [Function.comp_apply,h30,List.nil_append,law_seq,law_eq_run_of_coinFree _ (coinFree_putW ..),
    run_putW,PMF.pure_bind,law_eq_run_of_coinFree _ (cf_scan ..)]
  have e : Function.update (Function.update s 30 w) 32 (digits (q-1)) = regs (input s w) q 0 := by
    funext z
    by_cases h : z=30 <;> by_cases h' : z=31 <;> by_cases h'' : z=32 <;>
      simp_all [regs,input,Function.update_apply,digits]
  rw [e,← hlen,run_scan _ _ _ _ _ hq]
  simp

end Foundations.LamportResidueU
