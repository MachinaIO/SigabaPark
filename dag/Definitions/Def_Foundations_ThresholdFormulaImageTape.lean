import Definitions.Def_Foundations_ThresholdFormulaLookup

/-! Matrix image generator. Each requested row is compiled from its public
leaf path. The gate address and exponent of each requested column arrive on
the input tape as a framed word. The machine writes the entire sequence of
matrix entries in request order, without resetting the output tape. -/
namespace Foundations.ThresholdFormulaImageTape
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing GlueP GGMHM ElGamalM SigabaNeo.Lattices.Algo
open ThresholdFormulaLookup ThresholdFormulaPath ThresholdFormulaMatrix ThresholdFormulaSharing

def test (key val : Word) : Prog 42 :=
  putW 1 key ⨾ .prim (.eq 3 1 2) ⨾ .ifBit 2 (putW 4 val) (nop 4) ⨾ .prim (.clear 1) ⨾ .prim (.clear 2)

def scan (base : Word) : Table → Prog 42
  | [] => putW 4 base
  | (key,v)::xs => scan base xs ⨾ test key v

theorem run_test (k v : Word) (s : Store 42) (h1 : s 1=[]) (h2 : s 2=[]) :
    run (test k v) s=Function.update s 4 (if s 3=k then v else s 4) := by
  funext j
  by_cases h : s 3=k <;> by_cases j=1 <;> by_cases j=2 <;> by_cases j=4 <;>
    simp_all [test,run_seq,run_prim,Prim.apply,run_ifBit,hd,run_nop,run_putW,Function.update_apply]

theorem run_scan (base : Word) (t : Table) (s : Store 42) (h1 : s 1=[]) (h2 : s 2=[]) :
    run (scan base t) s=Function.update s 4 (lookup (s 3) base t) := by
  induction t with
  | nil => simp [scan,run_putW,lookup]
  | cons j t ih =>
    rw [scan,run_seq,ih,run_test _ _ _ (by simpa using h1) (by simpa using h2)]
    simp [lookup]

def batch (w K : ℕ) : List Table → Prog 42
  | [] => nop 41
  | t::ts => .prim (.clear 3) ⨾ rdN 3 0 2 (K+1) ⨾ scan (toBits w 0) t ⨾ mvL 41 4 w ⨾ batch w K ts

def values (w : ℕ) : List Table → List Word → Word
  | t::ts,k::ks => (lookup k (toBits w 0) t).take w ++ values w ts ks
  | _,_ => []

theorem run_batch (w K : ℕ) (ts : List Table) (ks : List Word) (hl : ts.length=ks.length)
    (hk : ∀ k∈ks,k.length≤K) (s : Store 42) (hi : s 0=encodeTuple ks) (h1 : s 1=[]) (h2 : s 2=[]) :
    run (batch w K ts) s 41=s 41++values w ts ks := by
  induction ts generalizing ks s with
  | nil => cases ks <;> simp_all [batch,values,run_nop]
  | cons t ts ih =>
    cases ks with
    | nil => simp at hl
    | cons k ks =>
      have hlen := hk k (by simp)
      simp only [batch,run_seq,run_prim,Prim.apply]
      rw [run_rdN (by decide) (by decide) (by decide) k (encodeTuple ks) _ _ (by simpa [encodeTuple_cons] using hi) (by simpa using h2) (by omega)]
      rw [run_scan _ _ _ (by simpa using h1) (by simpa using h2),run_mvL (by decide : (41:Fin 42)≠4)]
      rw [ih ks (by simpa using hl) (fun j h => hk j (by simp [h])) _ (by simp) (by simpa using h1) (by simpa using h2)]
      simp [values,List.append_assoc]

theorem scan_shape (a : Word) (t : Table) : (scan a t).LoopFree ∧ (scan a t).CoinFree := by
  induction t with
  | nil => exact ⟨loopFree_putW ..,coinFree_putW ..⟩
  | cons j t ih =>
    have k := coinFree_putW (1:Fin 42) j.1
    have v := coinFree_putW (4:Fin 42) j.2
    exact ⟨⟨ih.1,loopFree_putW ..,trivial,⟨loopFree_putW ..,trivial⟩,trivial,trivial⟩,by
      have a := ih.2; simp_all [scan,test,CoinFree,coinFreeB,nop]⟩

theorem shape (w K : ℕ) (ts : List Table) : (batch w K ts).LoopFree ∧ (batch w K ts).CoinFree := by
  induction ts with
  | nil => exact ⟨trivial,rfl⟩
  | cons t ts ih =>
    have s := scan_shape (toBits w 0) t
    have m := cf_mvL (41:Fin 42) 4 w
    have r := cf_rdN (3:Fin 42) 0 2 (K+1)
    exact ⟨⟨trivial,lf_rdN ..,s.1,lf_mvL ..,ih.1⟩,by
      have a := ih.2; have b := s.2; simp_all [batch,CoinFree,coinFreeB]⟩

noncomputable def machine (w K N : ℕ) (ts : List Table) := boundedM (batch w K ts) N

theorem image (w K N : ℕ) (ts : List Table) (ks : List Word) (hl : ts.length=ks.length)
    (hk : ∀ k∈ks,k.length≤K) (hn : (encodeTuple ks).length≤N) :
    (machine w K N ts).run (encodeTuple ks) = PMF.pure (values w ts ks) := by
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by omega : (encodeTuple ks).length≤N+1),
    run_batch _ _ _ _ hl hk _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore])]
  simp [inputStore]

theorem scan_count (a : Word) (t : Table) (B : ℕ) (hb : ∀ v∈t,v.1.length+v.2.length≤B) :
    pcount (scan a t)≤a.length+1+t.length*(B+10) := by
  induction t with
  | nil => simp [scan,pcount_putW]
  | cons j t ih =>
    have h := hb j (by simp)
    have ht := ih (fun k hk => hb k (by simp [hk]))
    simp only [scan,test,pcount,pcount_putW,nop,List.length_cons,Nat.succ_mul]
    omega

theorem batch_count (w K B R : ℕ) (ts : List Table)
    (h : ∀ t∈ts,t.length≤R ∧ ∀ v∈t,v.1.length+v.2.length≤B) :
    pcount (batch w K ts)≤1+ts.length*(8*K+3*w+R*(B+10)+16) := by
  induction ts with
  | nil => simp [batch,nop,pcount]
  | cons t ts ih =>
    obtain ⟨hr,hb⟩ := h t (by simp)
    have s := scan_count (toBits w 0) t B hb
    have p := Nat.mul_le_mul_right (B+10) hr
    have n := ih (fun t ht => h t (by simp [ht]))
    simp only [batch,pcount,pcount_rdN,pcount_mvL,List.length_cons]
    rw [Nat.succ_mul ts.length]
    simp only [length_toBits] at s
    omega

theorem budget (w K N B R : ℕ) (ts : List Table)
    (h : ∀ t∈ts,t.length≤R ∧ ∀ v∈t,v.1.length+v.2.length≤B) :
    (machine w K N ts).cost ≤ (KM+6*3^42*65*241)*
      (N+ts.length*(8*K+3*w+R*(B+10)+16)+3)^2 := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := batch_count w K B R ts h
  omega

end Foundations.ThresholdFormulaImageTape
