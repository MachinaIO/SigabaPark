import Definitions.Def_Foundations_WinternitzBatch
import Definitions.Def_Foundations_WinternitzR_Sim

/-! # Reading selected frames from a physical Winternitz table

Each selector addresses one of the uniform-width words on tape 2, or takes the
challenge word from tape 13. Reading preserves both source tapes. Unary
dispatch unrolls only the bounded numerical position, independently of the
table contents and message bits.
-/
namespace Foundations.WinternitzRead
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def dispatch (r : Fin 42) (F : ℕ → Prog 42) (i : ℕ) : ℕ → Prog 42
  | 0 => F i
  | k+1 => .ifBlank r (F i) (.prim (.tail r) ⨾ dispatch r F (i+1) k)

theorem dispatch_run (r : Fin 42) (F : ℕ → Prog 42) (i k j : ℕ) (s : Store 42)
    (hj : j≤k) (hr : s r=unary j) :
    run (dispatch r F i k) s = run (F (i+j)) (Function.update s r []) := by
  induction k generalizing i j s with
  | zero =>
    obtain rfl : j=0 := by omega
    simp [dispatch,← show s r=[] from hr,Function.update_eq_self]
  | succ k ih =>
    cases j with
    | zero =>
      have he : Function.update s r []=s := by rw [← show s r=[] from hr,Function.update_eq_self]
      simp [dispatch,run_ifBlank,hr,unary,he]
    | succ j =>
      rw [dispatch,run_ifBlank,if_neg (by simp [hr,unary,List.replicate_succ]),run_seq,run_prim,
        ih _ j _ (by omega) (by simp [Prim.apply,hr,unary,List.replicate_succ])]
      simp [Prim.apply,Function.update_idem,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem lf_dispatch (r : Fin 42) (F : ℕ → Prog 42) (h : ∀ i,(F i).LoopFree) (i k : ℕ) :
    (dispatch r F i k).LoopFree := by
  induction k generalizing i with
  | zero => exact h i
  | succ k ih => exact ⟨h i,trivial,ih _⟩
theorem cf_dispatch (r : Fin 42) (F : ℕ → Prog 42) (h : ∀ i,(F i).CoinFree) (i k : ℕ) :
    (dispatch r F i k).CoinFree := by
  induction k generalizing i with
  | zero => exact h i
  | succ k ih => simpa [dispatch,CoinFree,coinFreeB] using And.intro (h i) (ih (i+1))

theorem count_dispatch (r : Fin 42) (F : ℕ → Prog 42) (i k B : ℕ)
    (h : ∀ j,i ≤ j → j ≤ i+k → pcount (F j)≤B) :
    pcount (dispatch r F i k) ≤ (k+1)*(B+2) := by
  induction k generalizing i with
  | zero => have := h i le_rfl (by omega);simp [dispatch];omega
  | succ k ih =>
    have h' := ih (i+1) (fun j h₁ h₂ => h j (by omega) (by omega))
    have := h i le_rfl (by omega)
    simp only [Nat.succ_mul] at h'
    simp only [dispatch,pcount,Nat.succ_mul];omega

/-- A missing index denotes the challenge on tape 13. -/
def source (tbl : List (List Bool)) (y : List Bool) : Option ℕ → List Bool
  | none => y
  | some i => tbl.getD i []

def valid (N : ℕ) (ix : Option ℕ) : Prop := ∀ i,ix=some i → i<N

def read (n : ℕ) : Option ℕ → Prog 42
  | none => .prim (.copy 12 13) ⨾ frmN 8 12 n
  | some i => .prim (.copy 12 2) ⨾ dropL 12 (i*(2*n+1)) ⨾ mvL 8 12 (2*n+1) ⨾ .prim (.clear 12)

theorem read_run (n : ℕ) (ix : Option ℕ) (tbl : List (List Bool)) (y : List Bool) (s : Store 42)
    (hv : valid tbl.length ix) (hw : ∀ z∈tbl,z.length=n) (hy : y.length≤n)
    (h2 : s 2=encodeTuple tbl) (h13 : s 13=y) (h12 : s 12=[]) :
    run (read n ix) s=Function.update s 8 (s 8++MultiTapeTM.frame (source tbl y ix)) := by
  cases ix with
  | none =>
    rw [read,run_seq,run_prim,run_frmN (by decide) _ _ (by simpa [Prim.apply,h13] using hy)]
    funext j;by_cases a : j=8 <;> by_cases b : j=12 <;> simp_all [Prim.apply,source,Function.update_apply]
  | some i =>
    have hi := hv i rfl
    obtain ⟨a,b,z,ht,ha⟩ : ∃ a b z,tbl=a++z::b ∧ a.length=i := by
      refine ⟨tbl.take i,tbl.drop (i+1),tbl[i],?_,by simp;omega⟩
      rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
    subst tbl
    have hlen : (encodeTuple a).length=i*(2*n+1) := by
      rw [Glue.length_encodeTuple_eq _ n (fun z hz => hw z (by simp [hz])),ha]
    have zlen : (MultiTapeTM.frame z).length=2*n+1 := by rw [length_frame,hw z (by simp)]
    have he : encodeTuple (a++z::b)=encodeTuple a++(MultiTapeTM.frame z++encodeTuple b) := by
      simp [encodeTuple,List.append_assoc]
    have hd : (encodeTuple (a++z::b)).drop (i*(2*n+1))=MultiTapeTM.frame z++encodeTuple b := by
      rw [he,List.drop_left' hlen]
    have ht : (MultiTapeTM.frame z++encodeTuple b).take (2*n+1)=MultiTapeTM.frame z := List.take_left' zlen
    have hs : source (a++z::b) y (some i)=z := by
      subst i;rw [source,List.getD_append_right _ _ _ _ le_rfl];simp
    rw [read,run_seq,run_prim,run_seq,run_dropL,run_seq,run_mvL (by decide),run_prim,hs]
    funext j;by_cases a' : j=8 <;> by_cases b' : j=12 <;>
      simp_all [Prim.apply,Function.update_apply]

def gather (n : ℕ) : List (Option ℕ) → Prog 42
  | [] => Prog.nop 8
  | i::is => read n i ⨾ gather n is

theorem gather_run (n : ℕ) (ix : List (Option ℕ)) (tbl : List (List Bool)) (y : List Bool) (s : Store 42)
    (hv : ∀ i∈ix,valid tbl.length i) (hw : ∀ z∈tbl,z.length=n) (hy : y.length≤n)
    (h2 : s 2=encodeTuple tbl) (h13 : s 13=y) (h12 : s 12=[]) :
    run (gather n ix) s=Function.update s 8 (s 8++encodeTuple (ix.map (source tbl y))) := by
  induction ix generalizing s with
  | nil => simp [gather,run_nop,encodeTuple_nil,Function.update_eq_self]
  | cons i is ih =>
    rw [gather,run_seq,read_run _ _ _ _ _ (hv _ (by simp)) hw hy h2 h13 h12,
      ih _ (fun i hi => hv i (by simp [hi])) (by simpa using h2) (by simpa using h13) (by simpa using h12)]
    simp [encodeTuple_cons,Function.update_idem,List.append_assoc]

theorem lf_read (n : ℕ) (i : Option ℕ) : (read n i).LoopFree := by
  cases i with
  | none => exact ⟨trivial,lf_frmN ..⟩
  | some i => exact ⟨trivial,lf_dropL ..,lf_mvL ..,trivial⟩

theorem cf_read (n : ℕ) (i : Option ℕ) : (read n i).CoinFree := by
  cases i with
  | none => simpa [read,CoinFree,coinFreeB] using cf_frmN (8 : Fin 42) 12 n
  | some i =>
    have a := cf_dropL (12 : Fin 42) (i*(2*n+1))
    have b := cf_mvL (8 : Fin 42) 12 (2*n+1)
    simpa [read,CoinFree,coinFreeB] using And.intro a b
theorem lf_gather (n : ℕ) : ∀ is,(gather n is).LoopFree
  | [] => trivial
  | i::is => ⟨lf_read ..,lf_gather n is⟩
theorem cf_gather (n : ℕ) : ∀ is,(gather n is).CoinFree
  | [] => by rfl
  | i::is => by simpa [gather,CoinFree,coinFreeB] using And.intro (cf_read n i) (cf_gather n is)

def readCost (n N : ℕ) := (N+3)*(2*n+1)+5*n+10
theorem read_count (n N : ℕ) (i : Option ℕ) (h : valid N i) : pcount (read n i) ≤ readCost n N := by
  cases i with
  | none => simp [read,pcount,pcount_frmN,readCost];omega
  | some i =>
    have hi := Nat.mul_le_mul_right (2*n+1) (h i rfl).le
    simp [read,pcount,pcount_mvL,pcount_dropL,readCost,Nat.add_mul];omega

theorem gather_count (n N : ℕ) (is : List (Option ℕ)) (h : ∀ i∈is,valid N i) :
    pcount (gather n is) ≤ is.length*readCost n N+1 := by
  induction is with
  | nil => simp [gather,Prog.nop,pcount]
  | cons i is ih =>
    have h₁ := read_count n N i (h i (by simp))
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    simp [gather,pcount,Nat.add_mul];omega

end Foundations.WinternitzRead
