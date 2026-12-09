import Definitions.Def_Foundations_CounterToken
import Definitions.Def_Foundations_ClockOTP
/-! Boneh–Shoup §18.5.1. Input is the runtime little-endian server slot. The generator emits a fixed number of fixed-width words in descending order, repeating zero only when the lower endpoint would precede the epoch. -/
namespace Foundations.SlotEnumeration
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing MultiTapeTM GlueP GGMHM ElGamalM

/-- Binary borrow, with a positive input. -/
def borrow : ℕ → Prog 42
  | 0 => nop 2
  | w+1 => .ifBit 1 (.prim (.snoc 2 false) ⨾ .prim (.tail 1) ⨾ mvL 2 1 w)
      (.prim (.snoc 2 true) ⨾ .prim (.tail 1) ⨾ borrow w)
theorem borrow_shape (w : ℕ) : (borrow w).LoopFree ∧ (borrow w).CoinFree := by
  induction w with
  | zero => exact ⟨trivial,rfl⟩
  | succ w ih =>
    refine ⟨⟨⟨trivial,trivial,lf_mvL ..⟩,trivial,trivial,ih.1⟩,?_⟩
    have h := cf_mvL (2:Fin 42) 1 w
    have i := ih.2
    simp only [CoinFree] at *;simp [borrow,coinFreeB,h,i]
theorem borrow_run (w a : ℕ) (s : Store 42) (h : s 1=toBits w (a+1)) :
    run (borrow w) s = Function.update (Function.update s 1 []) 2 (s 2 ++ toBits w a) := by
  induction w generalizing s a with
  | zero =>
    simp [toBits] at h
    funext j;by_cases hj : j=1 <;> by_cases h2 : j=2 <;> simp_all [borrow,toBits,run_nop]
  | succ w ih =>
    rw [borrow,run_ifBit,h,toBits]
    by_cases bit : (a+1)%2=1
    · have b : a%2≠1 := by omega
      have d : (a+1)/2=a/2 := by omega
      simp only [bit,decide_true,hd,ite_true,run_seq,run_prim,Prim.apply,run_mvL (show (2:Fin 42)≠1 by decide)]
      funext j;by_cases h1 : j=1 <;> by_cases h2 : j=2 <;> simp_all [toBits,b,d,List.append_assoc]
    · have b : a%2=1 := by omega
      have d : (a+1)/2=a/2+1 := by omega
      simp only [bit,decide_false,hd,Bool.false_eq_true,ite_false,run_seq,run_prim,Prim.apply]
      rw [ih (a/2) _ (by simp [h,toBits,d])]
      funext j;by_cases h1 : j=1 <;> by_cases h2 : j=2 <;> simp_all [toBits,b,d,List.append_assoc]

def rise (w : ℕ) : ℕ → Prog 42
  | 0 => nop 1
  | n+1 => putW 2 [] ⨾ CounterToken.bump w ⨾ .prim (.copy 1 2) ⨾ rise w n

def words (w a : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => toBits w a ++ words w (a-1) n

def descend (w : ℕ) : ℕ → Prog 42
  | 0 => nop 1
  | n+1 => .prim (.copy 3 1) ⨾ mvL 41 3 w ⨾ .prim (.eq 1 4 5) ⨾
      (.ifBit 5 (nop 1) (putW 2 [] ⨾ borrow w ⨾ .prim (.copy 1 2))) ⨾ descend w n
def program (w c : ℕ) : Prog 42 :=
  .prim (.copy 1 0) ⨾ putW 4 (toBits w 0) ⨾ rise w c ⨾ descend w (2*c+1)
noncomputable def machine (w c : ℕ) := boundedM (program w c) w

theorem rise_run (w n a : ℕ) (s : Store 42) (h : s 1=toBits w a) :
    let u := run (rise w n) s
    u 1=toBits w (a+n) ∧ u 4=s 4 ∧ u 41=s 41 := by
  induction n generalizing a s with
  | zero => simp [rise,run_nop,h]
  | succ n ih =>
    simp only [rise,run_seq,run_putW,run_prim,Prim.apply]
    rw [CounterToken.bump_run w a _ (by simpa using h)]
    generalize hu : (Function.update _ 1 _ : Store 42) = u
    have hu1 : u 1=toBits w (a+1) := by rw [←hu];simp
    simpa [←hu,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1) u hu1

theorem descend_run (w n a : ℕ) (s : Store 42) (ha : a<2^w)
    (h : s 1=toBits w a) (z : s 4=toBits w 0) :
    run (descend w n) s 41=s 41 ++ words w a n := by
  induction n generalizing a s with
  | zero => simp [descend,run_nop,words]
  | succ n ih =>
    simp only [descend,run_seq,run_prim,Prim.apply,run_mvL (show (41:Fin 42)≠3 by decide),run_ifBit]
    cases a with
    | zero => simp [h,z,hd,run_nop,words,ih 0 _ ha,List.append_assoc]
    | succ a =>
      have ne : toBits w (a+1) ≠ toBits w 0 := by
        intro e
        have v := (SchnorrM.SchnorrImpl.toBits_inj ha (by omega)).mp e
        omega
      simp [h,z,ne,hd,run_seq,run_prim,Prim.apply,run_putW,words]
      rw [borrow_run w a _ (by simp [h])]
      rw [ih a _ (by omega) (by simp) (by simp [z])]
      simp [List.take_of_length_le (show (toBits w (a+1)).length≤w by simp),List.append_assoc]

theorem loopFree (w c : ℕ) : (program w c).LoopFree := by
    have r : ∀ n,(rise w n).LoopFree := by intro n;induction n with
      | zero => trivial
      | succ n ih => exact ⟨loopFree_putW ..,(CounterToken.bump_shape ..).1,trivial,ih⟩
    have d : ∀ n,(descend w n).LoopFree := by intro n;induction n with
      | zero => trivial
      | succ n ih => exact ⟨trivial,lf_mvL ..,trivial,⟨trivial,loopFree_putW ..,(borrow_shape ..).1,trivial⟩,ih⟩
    exact ⟨trivial,loopFree_putW ..,r _,d _⟩

theorem coinFree (w c : ℕ) : (program w c).CoinFree := by
    have r : ∀ n,(rise w n).CoinFree := by intro n;induction n with
      | zero => rfl
      | succ n ih => exact SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (CounterToken.bump_shape ..).2 (SchnorrM.SchnorrImpl.cf_seq rfl ih))
    have d : ∀ n,(descend w n).CoinFree := by intro n;induction n with
      | zero => rfl
      | succ n ih =>
        have b := (borrow_shape w).2
        have m := cf_mvL (41:Fin 42) 3 w
        simp only [CoinFree] at *
        simp [descend,coinFreeB,b,m,ih,putW,Prog.nop]
    exact SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (r _) (d _)))

theorem run_machine (w c a : ℕ) (ha : a+c<2^w) :
    (machine w c).run (toBits w a) = PMF.pure (words w (a+c) (2*c+1)) := by
  rw [machine,run_boundedM _ (loopFree ..) (coinFree ..)]
  simp only [List.take_of_length_le (show (toBits w a).length≤w+1 by simp),program,run_seq,run_prim,Prim.apply,run_putW]
  let s : Store 42 := Function.update (Function.update (inputStore 0 (toBits w a)) 1 (toBits w a)) 4 (toBits w 0)
  have g := rise_run w c a s (by simp [s])
  change PMF.pure (run (descend w (2*c+1)) (run (rise w c) s) 41) = _
  rw [descend_run w _ (a+c) _ ha g.1 (by simpa [s] using g.2.1),g.2.2]
  simp [s,inputStore]

def slots (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => a :: slots (a-1) n

theorem encode (w a n : ℕ) : words w a n = (slots a n).flatMap (toBits w) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [words,slots,ih]

theorem membership (a n j : ℕ) :
    j ∈ slots a (n+1) ↔ a-n ≤ j ∧ j ≤ a := by
  induction n generalizing a with
  | zero => simp [slots];omega
  | succ n ih =>
    rw [slots,List.mem_cons,ih]
    omega

theorem window (a c j : ℕ) :
    j ∈ slots (a+c) (2*c+1) ↔ j ∈ ClockOTP.window a c := by
  rw [membership,ClockOTP.window,Finset.mem_Icc];omega

theorem borrow_count (w : ℕ) : (borrow w).pcount ≤ CounterToken.count w := by
  induction w with
  | zero => decide
  | succ w ih =>
    simp only [borrow,pcount,pcount_mvL]
    unfold CounterToken.count at *
    nlinarith

def unitCost (w : ℕ) := CounterToken.count w + 2*w+20
theorem rise_count (w n : ℕ) : (rise w n).pcount ≤ 1+n*unitCost w := by
  induction n with
  | zero => simp [rise,descend,Prog.nop,pcount]
  | succ n ih =>
    have b := CounterToken.bump_size w
    simp [rise,pcount,pcount_putW]
    unfold unitCost at *
    nlinarith
theorem descend_count (w n : ℕ) : (descend w n).pcount ≤ 1+n*unitCost w := by
  induction n with
  | zero => simp [rise,descend,Prog.nop,pcount]
  | succ n ih =>
    have b := borrow_count w
    simp [descend,pcount,pcount_putW,pcount_mvL,Prog.nop]
    unfold unitCost at *
    nlinarith

def bound (w c : ℕ) := (GGMHM.KM+6*3^42*65*241)*(2*w+10+(3*c+1)*unitCost w)^2
theorem cost (w c : ℕ) : (machine w c).cost ≤ bound w c := by
  apply (cost_boundedM_le _ (loopFree ..) _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have r := rise_count w c
  have d := descend_count w (2*c+1)
  simp [program,pcount,pcount_putW]
  nlinarith

end Foundations.SlotEnumeration
