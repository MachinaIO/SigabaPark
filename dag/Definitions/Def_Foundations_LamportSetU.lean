import Definitions.Def_Foundations_LamportMap

/-!
# Substitution of the one-way challenge in a framed public key

The program copies a fixed-width frame per unary position bit, drops the old
entry, appends the challenge and copies the suffix. The original key words
remain on the caller's other tapes.
-/
namespace Foundations.LamportSetU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def cursor (s : Store 42) (j : ℕ) (pre rest : List Bool) :=
  Function.update (Function.update (Function.update s 30 (List.replicate j true)) 11 pre) 12 rest

def prefixP (n : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 30
  | k+1 => .ifBlank 30 (Prog.nop 30) (.prim (.tail 30) ⨾ mvL 11 12 (2*n+1) ⨾ prefixP n k)

theorem prefix_run (n k j : ℕ) (s : Store 42) (pre : List Bool) (ys : List (List Bool))
    (hk : j ≤ k) (hj : j ≤ ys.length) (hw : ∀ y∈ys,y.length=n) :
    run (prefixP n k) (cursor s j pre (encodeTuple ys)) =
      cursor s 0 (pre ++ encodeTuple (ys.take j)) (encodeTuple (ys.drop j)) := by
  induction k generalizing j pre ys with
  | zero =>
    have : j=0 := by omega
    simp [this,prefixP,run_nop,encodeTuple_nil]
  | succ k ih =>
    cases j with
    | zero => simp [prefixP,run_ifBlank,cursor,run_nop,encodeTuple_nil]
    | succ j =>
      cases ys with
      | nil => simp at hj
      | cons y ys =>
        have hy : (MultiTapeTM.frame y).length=2*n+1 := by rw [length_frame,hw y (by simp)]
        have htake : (MultiTapeTM.frame y ++ encodeTuple ys).take (2*n+1)=MultiTapeTM.frame y :=
          List.take_left' hy
        have hdrop : (MultiTapeTM.frame y ++ encodeTuple ys).drop (2*n+1)=encodeTuple ys :=
          List.drop_left' hy
        rw [prefixP,run_ifBlank,if_neg (by simp [cursor,List.replicate_succ]),run_seq,run_seq]
        have e : run (mvL 11 12 (2*n+1)) (run (.prim (.tail 30)) (cursor s (j+1) pre (encodeTuple (y::ys)))) =
          cursor s j (pre ++ MultiTapeTM.frame y) (encodeTuple ys) := by
          rw [run_mvL (by decide)]
          funext i
          by_cases h : i=11 <;> by_cases h' : i=12 <;> by_cases h'' : i=30 <;>
            simp_all [cursor,run_prim,Prim.apply,Function.update_apply,encodeTuple_cons,List.replicate_succ]
        rw [e,ih j _ ys (by omega) (by simpa using hj) (fun u hu => hw u (by simp [hu]))]
        simp [encodeTuple_cons,List.append_assoc]

def replaceP (n k : ℕ) : Prog 42 :=
  prefixP n k ⨾ dropL 12 (2*n+1) ⨾ frmN 11 13 n ⨾ mvL 11 12 (k*(2*n+1))

theorem replace_run (n k j : ℕ) (s : Store 42) (ys : List (List Bool)) (y : List Bool)
    (hk : ys.length=k) (hj : j<k) (hw : ∀ z∈ys,z.length=n) (hy : s 13=y) (hl : y.length=n) :
    run (replaceP n k) (cursor s j [] (encodeTuple ys)) =
      cursor (Function.update s 13 []) 0 (encodeTuple (ys.set j y)) [] := by
  obtain ⟨a,b,z,hys,ha⟩ : ∃ a b z, ys=a++z::b ∧ a.length=j := by
    refine ⟨ys.take j,ys.drop (j+1),ys[j],?_,?_⟩
    · rw [← List.drop_eq_getElem_cons (by omega),List.take_append_drop]
    · simp; omega
  subst ys
  have hz := hw z (by simp)
  have hb := Glue.length_encodeTuple_eq b n (fun x hx => hw x (by simp [hx]))
  have hb' : (encodeTuple b).length ≤ k*(2*n+1) := by
    rw [hb]; apply Nat.mul_le_mul_right; simp at hk; omega
  have ht : (a++z::b).take j=a := List.take_left' ha
  have hd : (a++z::b).drop j=z::b := List.drop_left' ha
  have hfr : (MultiTapeTM.frame z).length=2*n+1 := by rw [length_frame,hz]
  have hdr : (MultiTapeTM.frame z ++ encodeTuple b).drop (2*n+1)=encodeTuple b := List.drop_left' hfr
  rw [replaceP,run_seq,prefix_run _ _ _ _ _ _ (by omega) (by omega) hw,ht,hd,run_seq,run_dropL,
    run_seq,run_frmN (by decide) _ _ (by simpa [cursor,hy] using hl.le),run_mvL (by decide)]
  have henc : (encodeTuple a ++ MultiTapeTM.frame y) ++ encodeTuple b =
      encodeTuple ((a++z::b).set j y) := by
    subst j
    simp [encodeTuple,List.append_assoc]
  funext i
  by_cases h : i=11 <;> by_cases h' : i=12 <;> by_cases h'' : i=13 <;> by_cases h₃ : i=30 <;>
    simp_all [cursor,hy,encodeTuple_cons,hdr,List.take_of_length_le hb',
      List.drop_eq_nil_iff.mpr hb',Function.update_apply]

theorem lf_prefix (n : ℕ) : ∀ k,(prefixP n k).LoopFree
  | 0 => trivial
  | k+1 => ⟨trivial,trivial,lf_mvL ..,lf_prefix n k⟩

theorem cf_prefix (n k : ℕ) : (prefixP n k).CoinFree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := cf_mvL (11 : Fin 42) 12 (2*n+1)
    simp only [Prog.CoinFree] at *
    simp [prefixP,Prog.nop,Prog.coinFreeB,h,ih]

theorem count_prefix (n k : ℕ) : pcount (prefixP n k) = k*(2*(2*n+1)+4)+1 := by
  induction k with
  | zero => simp [prefixP,Prog.nop,pcount]
  | succ k ih => simp only [prefixP,pcount,Prog.nop,pcount_mvL,ih];ring

theorem lf_replace (n k : ℕ) : (replaceP n k).LoopFree :=
  ⟨lf_prefix ..,lf_dropL ..,lf_frmN ..,lf_mvL ..⟩

theorem cf_replace (n k : ℕ) : (replaceP n k).CoinFree := by
  have a := cf_prefix n k
  have b := cf_dropL (12 : Fin 42) (2*n+1)
  have c := cf_frmN (11 : Fin 42) 13 n
  have d := cf_mvL (11 : Fin 42) 12 (k*(2*n+1))
  simp only [Prog.CoinFree] at *
  simp [replaceP,Prog.coinFreeB,a,b,c,d]

theorem count_replace (n k : ℕ) : pcount (replaceP n k) =
    k*(2*(2*n+1)+4)+1+(2*n+2)+(5*n+2)+(2*(k*(2*n+1))+1) := by
  simp only [replaceP,pcount,count_prefix,pcount_dropL,pcount_frmN,pcount_mvL]; ring

end Foundations.LamportSetU
