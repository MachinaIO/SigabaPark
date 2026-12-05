import Definitions.Def_Foundations_DH_Machines
import SigabaNeoStd.Machines.Prog.Lookup
import CslibFrontier.Probability.BitString.SubsetSum

/-! The subset-sum generator with public weights in the finite control.
Tape zero holds the unconsumed seed and tape four holds the accumulator.
Each round consumes one seed bit and conditionally adds one public weight. -/
namespace Foundations.SubsetSumTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ModArith

def rounds (W : ℕ) : List ℕ → Prog 20
  | [] => nop 4
  | a::as => .prim (.pop 0 7) ⨾ putW 5 (toBits W a) ⨾ mmAdd ⨾ rounds W as
def program (W q : ℕ) (a : List ℕ) : Prog 20 :=
  putW 3 (toBits W q) ⨾ putW 4 (toBits W 0) ⨾ rounds W a
noncomputable def generator (W q : ℕ) (a : List ℕ) :=
  (program W q a).toMachine 0 4 a.length

theorem round_flags (W : ℕ) (as : List ℕ) : (rounds W as).WF ∧ (rounds W as).CoinFree := by
  induction as with
  | nil => exact ⟨trivial,rfl⟩
  | cons a as ih =>
    refine ⟨⟨trivial,wf_putW ..,wf_of_wfB (by decide),ih.1⟩,?_⟩
    have h := coinFree_putW (5 : Fin 20) (toBits W a)
    have c : mmAdd.CoinFree := rfl
    have i := ih.2
    simp only [rounds,CoinFree,coinFreeB,Bool.and_eq_true] at *
    exact ⟨trivial,h,c,i⟩

theorem flags (W q : ℕ) (as : List ℕ) : (program W q as).WF ∧ (program W q as).CoinFree := by
  obtain ⟨hw,hc⟩ := round_flags W as
  refine ⟨⟨wf_putW ..,wf_putW ..,hw⟩,?_⟩
  have h := coinFree_putW (3 : Fin 20) (toBits W q)
  have g := coinFree_putW (4 : Fin 20) (toBits W 0)
  simp only [program,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨h,g,hc⟩

theorem eval {W q : ℕ} [NeZero q] (hw : 2*q ≤ 2^W) :
    ∀ (n : ℕ) (a : Fin n → ZMod q) (s : Fin n → Bool) (z : ZMod q) (t : Store 20),
    t 0=List.ofFn s → t 3=toBits W q → t 4=toBits W z.val → (∀ i : Fin 20, 9 ≤ i.val → t i=[]) →
    run (rounds W (List.ofFn (fun i => (a i).val))) t 4 =
      toBits W ((z + BitString.SubsetSum.hash a s).val) := by
  have hq := NeZero.pos q
  have hq' : q<2^W := by omega
  have hW : 0<W := by
    by_contra! he
    obtain rfl : W=0 := by omega
    simp at hw
    omega
  intro n
  induction n with
  | zero => intro a s z t h₀ h₃ h₄ hc; simpa [rounds,BitString.SubsetSum.hash] using h₄
  | succ n ih =>
    intro a s z t h₀ h₃ h₄ hc
    rw [List.ofFn_succ] at h₀ ⊢
    simp only [rounds,run_seq,run_prim,run_putW]
    let t' := Function.update (Prim.apply (.pop 0 7) t) 5 (toBits W (a 0).val)
    have h0 : t' 0=List.ofFn (fun j => s j.succ) := by simp [t',Prim.apply,h₀]
    have h3 : t' 3=toBits W q := by simp [t',Prim.apply,h₃]
    have h4 : t' 4=toBits W z.val := by simp [t',Prim.apply,h₄]
    have h5 : t' 5=toBits W (a 0).val := by simp [t']
    have h7 : hd (t' 7)=s 0 := by simp [t',Prim.apply,h₀,hd]
    have hc' (i : Fin 20) (hi : 9 ≤ i.val) : t' i=[] := by
      have hn (j : Fin 20) (hj : j.val<9) : i≠j := fun h => by subst j; omega
      simp [t',Prim.apply,Function.update_of_ne (hn _ (by decide : (5:Fin 20).val<9)),
        Function.update_of_ne (hn _ (by decide : (7:Fin 20).val<9)),
        Function.update_of_ne (hn _ (by decide : (0:Fin 20).val<9)),hc i hi]
    have vq := toBits_lt_val hq'
    have vz := toBits_lt_val (z.val_lt.trans hq')
    have va := toBits_lt_val ((a 0).val_lt.trans hq')
    have ew : t' 3 ≠ [] := fun e => by have := congrArg List.length (h3.symm.trans e); simp at this; omega
    change run (rounds W _) (run mmAdd t') 4 = _
    rw [run_mmAdd _ hc' ew (by simpa [h3,vq] using hw) (by simp [h4,h3]) (by simp [h5,h3])
      (by simpa [h4,h3,vz,vq] using z.val_lt) (by simpa [h5,h3,va,vq] using (a 0).val_lt),h7]
    let u := z + if s 0 then a 0 else 0
    have add : (cond (s 0) (addModW (t' 3) (t' 4) (t' 5)) (t' 4)) = toBits W u.val := by
      cases h : s 0 <;> simp [u,h,h3,h4,h5,addModW,vq,vz,va,ZMod.val_add]
    rw [add,ih (fun j => a j.succ) (fun j => s j.succ) u _ (by simpa using h0) (by simpa using h3)
      (by simp) (fun i hi => by
        have h : i≠4 := fun e => by subst i; simp at hi
        simpa [Function.update_of_ne h] using hc' i hi)]
    simp [u,BitString.SubsetSum.hash,Fin.sum_univ_succ,add_assoc]

theorem law {W q n : ℕ} [NeZero q] (hw : 2*q≤2^W) (a : Fin n → ZMod q) (s : Fin n → Bool) :
    (generator W q (List.ofFn (fun i => (a i).val))).run (List.ofFn s) =
      PMF.pure (toBits W (BitString.SubsetSum.hash a s).val) := by
  rw [generator,run_toMachine _ (flags ..).1 _ _ _ _ (by simp),law_eq_run_of_coinFree _ (flags ..).2,PMF.pure_map]
  simp only [program,run_seq,run_putW]
  apply congrArg PMF.pure
  let t := Function.update (Function.update (inputStore (0:Fin 20) (List.ofFn s)) 3 (toBits W q)) 4 (toBits W 0)
  simpa only [zero_add] using eval hw n a s 0 t (by simp [t,inputStore]) (by simp [t]) (by simp [t]) (fun i hi => by
    have hn (j : Fin 20) (hj : j.val<9) : i≠j := fun h => by subst j; omega
    simp [t,Function.update_of_ne (hn _ (by decide : (4:Fin 20).val<9)), Function.update_of_ne (hn _ (by decide : (3:Fin 20).val<9)),inputStore,hn _ (by decide : (0:Fin 20).val<9)])

theorem write_len (i : Fin 20) (w : List Bool) (L : ℕ) : lenBound (putW i w) L=L+w.length := by
  induction w with
  | nil => simp [putW,lenBound,Prim.grow]
  | cons b w ih => simp [putW,lenBound,Prim.grow,ih]; omega

def writeTime (W M : ℕ) := (W+1)*(2*(M+W+1)+5)
def stepTime (W M : ℕ) := 2*M+3 + writeTime W M + 359*(M+1)^2
def stepSize (W : ℕ) := 36+60*(W+1)+4028
theorem write_time (i : Fin 20) (W v L M : ℕ) (h : L≤M) :
    timeBound (putW i (toBits W v)) L ≤ writeTime W M := by
  apply (timeBound_le_pcount _ (loopFree_putW ..) _).trans
  simp only [pcount_putW,length_toBits,writeTime]
  apply Nat.mul_le_mul_left; omega
theorem write_size (i : Fin 20) (W v : ℕ) : (putW i (toBits W v)).size ≤ 60*(W+1) := by
  simpa only [pcount_putW,length_toBits] using DHM.size_le_of_loopFree (loopFree_putW i (toBits W v))

theorem round_bounds (W M : ℕ) (as : List ℕ) (L : ℕ) (h : L+as.length*W≤M) :
    lenBound (rounds W as) L ≤ M ∧ timeBound (rounds W as) L ≤ as.length*stepTime W M+(2*M+3) ∧
    (rounds W as).size ≤ as.length*stepSize W+36 := by
  induction as generalizing L with
  | nil =>
    simp [rounds,nop,lenBound,timeBound,size,Prim.grow,Prim.pad] at *; omega
  | cons a as ih =>
    have hb : L+W+as.length*W≤M := by simp only [List.length_cons,Nat.succ_mul] at h; omega
    obtain ⟨l,t,s⟩ := ih (L+W) hb
    have hb' : L+W ≤ M := by omega
    have hA : lenBound mmAdd (L+W)=L+W ∧ timeBound mmAdd (L+W) ≤ 359*(L+W+1)^2 ∧ mmAdd.size=4028 :=
      bounds_of _ (by rfl) rfl rfl rfl _
    have hT : timeBound mmAdd (L+W) ≤ 359*(M+1)^2 := hA.2.1.trans (by gcongr)
    have wT := write_time 5 W a L M (by omega)
    have wS := write_size 5 W a
    simp only [rounds,lenBound,timeBound,size,Prim.grow,Prim.pad,Nat.add_zero,write_len,length_toBits,hA.1,
      hA.2.2,List.length_cons,Nat.succ_mul]
    exact ⟨l,by unfold stepTime at *; omega,by unfold stepSize at *; omega⟩

def maxLen (W n : ℕ) := n+2*W+n*W
def states (W n : ℕ) := 2*(60*(W+1))+n*stepSize W+40
def budget (W n : ℕ) :=
  let M := maxLen W n
  let S := states W n
  2*n+2+(2*writeTime W M+n*stepTime W M+(2*M+3))+(2*M+2)+6*S*3^20*Machine.entryBits 20 S 0

theorem cost (W q : ℕ) (as : List ℕ) : (generator W q as).cost ≤ budget W as.length := by
  let n := as.length
  let M := maxLen W n
  obtain ⟨l,t,s⟩ := round_bounds W M as (n+W+W) (by simp [M,maxLen,n]; omega)
  have h₀ := write_time 3 W q n M (by simp [M,maxLen]; omega)
  have h₁ := write_time 4 W 0 (n+W) M (by simp [M,maxLen]; omega)
  have hs : (program W q as).size+4 ≤ states W n := by
    have h := write_size 3 W q
    have g := write_size 4 W 0
    simp only [program,size,states,n]; omega
  have he : Machine.entryBits 20 ((program W q as).size+4) 0 ≤ Machine.entryBits 20 (states W n) 0 := by
    have := Nat.size_le_size hs; simp only [Machine.entryBits] at *; omega
  rw [generator,cost_toMachine]
  simp only [budget,totalTime,pow_zero,Nat.mul_one]
  change _ ≤ 2*n+2+_+(2*M+2)+_
  apply Nat.add_le_add _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) he)
  simp only [program,lenBound,timeBound,write_len,length_toBits]
  change 2*n+2+(_+(_+timeBound (rounds W as) (n+W+W)))+(2*lenBound (rounds W as) (n+W+W)+2) ≤ _
  dsimp only [M,n] at *
  omega

end Foundations.SubsetSumTape
