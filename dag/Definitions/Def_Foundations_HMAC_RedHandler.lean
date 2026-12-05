import Definitions.Def_Foundations_HMAC_RedInput
import Definitions.Def_Foundations_NMAC_QueryCheck
import Definitions.Def_Foundations_NMAC_NestMachine

/-! A single keyed-oracle step keeps the raw NMAC key as its state.
Invalid queries run the evaluator on the empty tuple and discard its digest. -/
namespace Foundations.HMAC.RedHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM
open Foundations.NMAC.QueryCheck

def flag (ok : Bool) : List Bool := if ok then [] else [true]
def arg (ok : Bool) (q k : List Bool) := encodeTuple [[],k,if ok then q else []]
def packP (L : ℕ) : Prog 42 :=
  .prim (.copy 12 2) ⨾ .ifBlank 9 (Prog.nop 1) (.prim (.clear 1)) ⨾
  frmL 5 L [4,2,1] ⨾ frmL 41 L [5,9,12]

def prepP (n m L : ℕ) : Prog 42 :=
  .prim (.copy 3 1) ⨾ checkP n m ⨾ packP L

theorem lf_pack (L : ℕ) : (packP L).LoopFree :=
  ⟨trivial,⟨trivial,trivial⟩,lf_frmL ..,lf_frmL ..⟩

theorem cf_pack (L : ℕ) : (packP L).CoinFree :=
  EtMR.cf_seq2 (by rfl) (EtMR.cf_seq2 (by rfl) (EtMR.cf_seq2 (cf_frmL ..) (cf_frmL ..)))

theorem lf_prep (n m L : ℕ) : (prepP n m L).LoopFree :=
  ⟨trivial,check_lf ..,lf_pack ..⟩

theorem cf_prep (n m L : ℕ) : (prepP n m L).CoinFree :=
  EtMR.cf_seq2 (by rfl) (EtMR.cf_seq2 (check_cf ..) (cf_pack ..))

def cap (q k : List Bool) := 10*(q.length+k.length+1)

noncomputable def prep (p : PrefixFreePRF.Params) (L : ℕ) : Machine :=
  parseM [1,2] (prepP p.blockLen p.maxBlocks L) (L+1) L

private theorem pack_run (q k : List Bool) (L : ℕ) (ok : Bool) (h : cap q k ≤ L) :
    let s := ld [1,2] [q,k]
    run (packP L) (view s (if ok then some [] else none)) 41 =
      encodeTuple [arg ok q k, flag ok,k] := by
  unfold cap at h
  cases ok <;>
    simp [packP,run_seq,run_prim,run_ifBlank,view,Prim.apply,ld,updApp,Function.update_apply] <;>
    rw [run_frmL_full 5 L [4,2,1] _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl|rfl) <;>
      (try simp [Function.update_apply]) <;> omega),
      run_frmL 41 L [5,9,12] _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl|rfl) <;>
      (try simp [clrL,Function.update_apply,PRFMAC.length_three]) <;> omega)] <;>
    simp [arg,flag,clrL,Function.update_apply]

theorem prep_run (p : PrefixFreePRF.Params) (q k : List Bool) (L : ℕ) (h : cap q k ≤ L) :
    (prep p L).run (encodeTuple [q,k]) =
      PMF.pure (encodeTuple [arg (accept p q) q k, flag (accept p q), k]) := by
  have hc := h
  unfold cap at hc
  rw [prep,run_parseM _ (by unfold Reserved; decide) _ (lf_prep ..) (cf_prep ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl|rfl) <;> omega)
    (by rw [PRFMAC.length_two];omega),prepP,run_seq,run_prim]
  have he : Prim.apply (.copy 3 1) (ld [1,2] [q,k]) = view (ld [1,2] [q,k]) (some q) := by
    funext i
    simp [Prim.apply,ld,updApp,view,Function.update_apply]
    split_ifs <;> subst_vars <;> simp_all
  rw [he,run_seq,run_checkP]
  exact congrArg PMF.pure (pack_run q k L (accept p q) h)

theorem prep_cost (p : PrefixFreePRF.Params) (L : ℕ) :
    (prep p L).cost ≤ KM*(L+2*(8*(L+1)+2)+p.maxBlocks*(10*p.blockLen+11)+30*L+30)^2 := by
  apply (cost_parseM_le _ (lf_prep ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [prepP,packP,pcount,check_count,pcount_frmL,Prog.nop]; omega

def finishP (L : ℕ) : Prog 42 :=
  .ifBlank 2 (rdN 4 1 39 (L+1)) (Prog.nop 1) ⨾ frmL 41 L [4,3]

theorem lf_finish (L : ℕ) : (finishP L).LoopFree :=
  ⟨⟨lf_rdN ..,trivial⟩,lf_frmL ..⟩

theorem cf_finish (L : ℕ) : (finishP L).CoinFree := by
  apply EtMR.cf_seq2 _ (cf_frmL ..)
  simpa [CoinFree,coinFreeB,Prog.nop] using (cf_rdN (4 : Fin 42) 1 39 (L+1))

noncomputable def finish (L : ℕ) := parseM [1,2,3] (finishP L) (L+1) L

theorem finish_run (k y : List Bool) (ok : Bool) (L : ℕ) (h : 12*(k.length+y.length+1) ≤ L) :
    (finish L).run (encodeTuple [MultiTapeTM.frame y,flag ok,k]) =
      PMF.pure (encodeTuple [if ok then y else [],k]) := by
  have hf : (flag ok).length ≤ 1 := by cases ok <;> decide
  rw [finish,run_parseM _ (by unfold Reserved; decide) _ (lf_finish ..) (cf_finish ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro a (rfl|rfl|rfl) <;>
        (try simp only [length_frame]) <;> omega) (by rw [PRFMAC.length_three,length_frame];omega)]
  cases ok <;> simp only [finishP,flag,Bool.false_eq_true,if_false,if_true,run_seq,run_ifBlank,
    ld,updApp,Function.update_apply] <;> norm_num
  all_goals try rw [run_rdN (by decide) (by decide) (by decide) y [] _ _
    (by simp) (by simp [Function.update_apply]) (by omega)]
  all_goals rw [run_frmL 41 L [4,3] _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl) <;>
    (try simp [Function.update_apply]) <;> omega)] <;> simp [Function.update_apply]

theorem finish_cost (L : ℕ) : (finish L).cost ≤ KM*(50*L+64)^2 := by
  apply (cost_parseM_le _ (lf_finish ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [finishP,pcount,pcount_rdN,pcount_frmL,Prog.nop]; omega

end Foundations.HMAC.RedHandler
