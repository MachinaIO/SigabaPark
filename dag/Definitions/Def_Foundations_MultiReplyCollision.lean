import Definitions.Def_Foundations_FixedScheduleMachine
import Definitions.Def_Foundations_HashAuthTape

/-! # Clocked equality test for all pairs of fixed-width replies
Each comparison copies the input twice, skips to two predetermined offsets,
reads exactly one block from each, and stops on the first match. -/
namespace Foundations.MultiReplyCollision
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GlueP GGMHM
abbrev W := List Bool

def extract (r : Fin 42) (n i : ℕ) : Prog 42 :=
  .prim (.copy 1 0) ⨾ dropL 1 (i*n) ⨾ .prim (.clear r) ⨾ mvL r 1 n

def check (n : ℕ) : List (ℕ × ℕ) → Prog 42
  | [] => putW 41 [false]
  | (i,j)::ps => extract 2 n i ⨾ extract 3 n j ⨾ .prim (.eq 2 3 4) ⨾
      .ifBit 4 (putW 41 [true]) (check n ps)

def segment (w : W) (n i : ℕ) := (w.drop (i*n)).take n

theorem check_run (n : ℕ) (ps : List (ℕ × ℕ)) (s : Store 42) :
    run (check n ps) s 41 = [ps.any (fun a => decide (segment (s 0) n a.1 = segment (s 0) n a.2))] := by
  induction ps generalizing s with
  | nil => simp [check,run_putW]
  | cons a ps ih =>
    rcases a with ⟨i,j⟩
    simp only [check,extract,run_seq,run_prim,Prim.apply,run_dropL,run_mvL (by decide : (2:Fin 42)≠1),
      run_mvL (by decide : (3:Fin 42)≠1),run_ifBit,List.any_cons]
    simp only [Function.update_self,Function.update_of_ne (by decide : (0:Fin 42)≠1),
      Function.update_of_ne (by decide : (0:Fin 42)≠2),Function.update_of_ne (by decide : (0:Fin 42)≠3),
      Function.update_of_ne (by decide : (0:Fin 42)≠4),Function.update_of_ne (by decide : (1:Fin 42)≠2),
      Function.update_of_ne (by decide : (1:Fin 42)≠3),Function.update_of_ne (by decide : (2:Fin 42)≠1),
      Function.update_of_ne (by decide : (2:Fin 42)≠3),Function.update_of_ne (by decide : (3:Fin 42)≠1),
      List.nil_append,hd]
    split <;> simp_all [segment,run_putW,ih] <;> rfl

theorem flags (n : ℕ) (ps : List (ℕ × ℕ)) : (check n ps).LoopFree ∧ (check n ps).CoinFree := by
  have ext (r : Fin 42) (i : ℕ) : (extract r n i).LoopFree ∧ (extract r n i).CoinFree :=
    ⟨⟨trivial,lf_dropL ..,trivial,lf_mvL ..⟩,SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq
      (cf_dropL ..) (SchnorrM.SchnorrImpl.cf_seq rfl (cf_mvL ..)))⟩
  induction ps with
  | nil => exact ⟨loopFree_putW ..,coinFree_putW ..⟩
  | cons a ps ih =>
    obtain ⟨i,j⟩ := a
    refine ⟨⟨(ext 2 i).1,(ext 3 j).1,trivial,loopFree_putW ..,ih.1⟩,?_⟩
    apply SchnorrM.SchnorrImpl.cf_seq (ext 2 i).2
    apply SchnorrM.SchnorrImpl.cf_seq (ext 3 j).2
    apply SchnorrM.SchnorrImpl.cf_seq (show (Prog.prim (.eq 2 3 4) : Prog 42).CoinFree from rfl)
    exact Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,ih.2⟩

def pairs (Q : ℕ) := ((List.range Q).product (List.range Q)).filter (fun a => decide (a.1<a.2))
noncomputable def machine (n Q : ℕ) := boundedM (check n (pairs Q)) (Q*n)

theorem segment_list (n : ℕ) (xs : List W) (len : ∀ w∈xs,w.length=n) (i : Fin xs.length) :
    segment xs.flatten n i.val = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    have hx := len x (.head ..)
    cases i using Fin.cases with
    | zero => simpa [segment] using (List.take_left' (l₂:=xs.flatten) hx)
    | succ i =>
      change ((x ++ xs.flatten).drop ((i.val+1)*n)).take n = xs.get i
      rw [Nat.succ_mul,Nat.add_comm,←List.drop_drop,List.drop_left' hx]
      exact ih (fun w hw => len w (.tail _ hw)) i

theorem machine_run (n Q : ℕ) (xs : List W) (hq : xs.length=Q) (width : ∀ w ∈ xs,w.length=n) :
    (machine n Q).run xs.flatten = PMF.pure [decide (¬xs.Nodup)] := by
  subst Q
  have size : xs.flatten.length = xs.length*n := by
    rw [List.length_flatten]
    rw [show xs.map List.length = List.replicate xs.length n from List.eq_replicate_iff.mpr ⟨by simp,by simpa using width⟩]
    simp
  rw [machine,run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega),check_run]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq,pairs,List.mem_filter,List.mem_product,List.mem_range]
  rw [List.nodup_iff_injective_get]
  constructor
  · rintro ⟨⟨i,j⟩,⟨mem,hlt⟩,eq⟩ inj
    obtain ⟨hi,hj⟩ := List.mem_product.mp mem
    let a : Fin xs.length := ⟨i,List.mem_range.mp hi⟩
    let b : Fin xs.length := ⟨j,List.mem_range.mp hj⟩
    have hv : xs.get a = xs.get b := (segment_list n xs width a).symm.trans (eq.trans (segment_list n xs width b))
    exact hlt.ne (congrArg Fin.val (inj hv))
  · intro fail
    unfold Function.Injective at fail
    push_neg at fail
    obtain ⟨i,j,eq,ne⟩ := fail
    have witness (i j : Fin xs.length) (lt : i<j) (v : xs.get i=xs.get j) :
        ∃ x : ℕ × ℕ, (x ∈ (List.range xs.length).product (List.range xs.length) ∧ x.1 < x.2) ∧
          segment xs.flatten n x.1 = segment xs.flatten n x.2 :=
      ⟨(i.val,j.val),⟨List.mem_product.mpr ⟨List.mem_range.mpr i.isLt,List.mem_range.mpr j.isLt⟩,lt⟩,
        (segment_list n xs width i).trans (v.trans (segment_list n xs width j).symm)⟩
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact witness i j lt eq
    · exact witness j i gt eq.symm

end Foundations.MultiReplyCollision
