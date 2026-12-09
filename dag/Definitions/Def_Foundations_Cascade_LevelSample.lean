import Definitions.Def_Foundations_NMAC_PairSample
import Definitions.Def_Foundations_Cascade_Hybrid

/-! # Sampling the cascade hybrid level within its polynomial clock

The hybrid uses the ideal game for all draws at or above the maximum depth.
Each fair bit contributes its weight capped at that depth. A final tape
prefix gives the exact capped level without writing an exponential unary word. -/
namespace Foundations.Cascade.LevelSample
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open Foundations.ElGamalM Foundations.GlueP Foundations.GGMHM
open SigabaNeo.Lattices.Algo (val)

def weighted (r : Fin 42) (weight : ℕ) : Prog 42 :=
  .coin 8 ⨾ .ifBit 8 (NumberKit.emitW r (unary (weight))) (Prog.nop r) ⨾ .prim (.clear 8)

def addUnary (s : Store 42) (r : Fin 42) (v : ℕ) : Store 42 :=
  Function.update s r (s r ++ unary v)

theorem law_weighted (s : Store 42) (r : Fin 42) (weight : ℕ) (hr : r ≠ 8) (hs : s 8 = []) :
    law (weighted r weight) s = (Probability.PMF.uniformOfFintype Bool).map fun b =>
      addUnary s r (if b then weight else 0) := by
  rw [weighted,law_seq,GlueP.law_coin',PMF.bind_map,← PMF.bind_pure_comp]
  congr 1
  funext b
  simp only [Function.comp_def,law_seq,law_ifBit,Function.update_self,hd_cons]
  cases b <;> simp only [List.head?_cons,Option.some.injEq,Bool.false_eq_true,ite_false,ite_true,
    law_eq_run_of_coinFree _ (NumberKit.coinFree_emitW ..),
    law_eq_run_of_coinFree (Prog.nop r) rfl,run_nop,NumberKit.run_emitW,
    PMF.pure_bind,law_prim]
  all_goals
    congr 1
    funext v
    by_cases hv : v = 8
    · subst v; simp [addUnary,Prim.apply,Function.update_apply,Ne.symm hr,hs]
    · by_cases hv' : v = r
      · subst v; simp [addUnary,Prim.apply,Function.update_apply,hr,unary]
      · simp [addUnary,Prim.apply,Function.update_apply,hv,hv']


def draw (cap k : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 1
  | m+1 => weighted 1 (min cap (2^k)) ⨾ draw cap (k+1) m

def weight (cap k : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then min cap (2^k) else 0) + weight cap (k+1) bs

private theorem clip_add (c a x y : ℕ) (h : min c x = min c y) :
    min c (min c a + x) = min c (a+y) := by omega

theorem cap_weight (cap : ℕ) (w : List Bool) (k : ℕ) :
    min cap (weight cap k w) = min cap (2^k * val w) := by
  induction w generalizing k with
  | nil => simp [weight,val]
  | cons b bs ih =>
    have h := ih (k+1)
    rw [weight,SigabaNeo.Lattices.Algo.val_cons]
    cases b <;> simp [pow_succ] at h ⊢
    · simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
    · rw [Nat.mul_add]
      simp only [Nat.mul_one]
      rw [show 2^k*(2*val bs) = 2^k*2*val bs by ring]
      exact clip_add cap _ _ _ h

theorem law_draw (cap m k : ℕ) (s : Store 42) (hs : s 8 = []) :
    law (draw cap k m) s = (uniformWord m).map fun w => addUnary s 1 (weight cap k w) := by
  induction m generalizing k s with
  | zero =>
    rw [draw,law_eq_run_of_coinFree (Prog.nop 1) rfl,run_nop,
      show uniformWord 0 = PMF.pure [] from BitString.uniformList_zero,PMF.pure_map]
    simp [weight,addUnary,unary]
  | succ m ih =>
    rw [draw,law_seq,law_weighted _ _ _ (by decide) hs,PMF.bind_map,
      show uniformWord (m+1) = _ from BitString.uniformList_succ m,PMF.map_bind]
    congr 1
    funext b
    simp only [Function.comp_apply]
    rw [ih _ _ (by simp [addUnary,hs]),PMF.map_comp]
    congr 1
    funext w
    simp [Function.comp_def,weight,addUnary,unary,List.replicate_append_replicate,List.append_assoc]

theorem draw_lf (cap k m : ℕ) : (draw cap k m).LoopFree := by
  induction m generalizing k with
  | zero => trivial
  | succ m ih => exact ⟨⟨trivial,⟨DHM.lf_emitW ..,trivial⟩,trivial⟩,ih _⟩

theorem draw_count (cap k m : ℕ) : pcount (draw cap k m) ≤ (cap+5)*m+1 := by
  induction m generalizing k with
  | zero => simp [draw,pcount,Prog.nop]
  | succ m ih =>
    simp only [draw,weighted,pcount,DHM.pcount_emitW,unary,List.length_replicate]
    have h := ih (k+1)
    rw [Nat.mul_succ]
    simp [Prog.nop,pcount] at *
    omega

def prog (cap t : ℕ) : Prog 42 := draw cap 0 t ⨾ mvL 41 1 cap
noncomputable def machine (cap t : ℕ) := pM (prog cap t) 0

theorem run_machine (cap t : ℕ) :
    (machine cap t).run [] = (NumberKit.expSampler (2^t) t).map fun i => unary (min cap i) := by
  rw [machine,run_pM_law _ (show (prog cap t).LoopFree from ⟨draw_lf ..,lf_mvL ..⟩) 0 [] le_rfl,
    prog,law_seq,law_draw _ _ _ _ (by simp [inputStore]),PMF.bind_map,PMF.map_bind,
    ← PMF.bind_pure_comp,← LamportR.bind_coins]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hv := SigabaNeo.Lattices.Algo.val_lt w
  rw [BitString.length_of_mem_support_uniformList hw] at hv
  simp only [Function.comp_apply,law_eq_run_of_coinFree _ (cf_mvL ..),PMF.pure_map,
    run_mvL (by decide : (41 : Fin 42) ≠ 1),Nat.mod_eq_of_lt hv]
  simp [addUnary,inputStore,unary,List.take_replicate,cap_weight]

theorem cost_machine (cap t : ℕ) : (machine cap t).cost ≤
    KM*(0+((cap+5)*t+1+(2*cap+1))+1)^2 := by
  apply (cost_pM_le _ (show (prog cap t).LoopFree from ⟨draw_lf ..,lf_mvL ..⟩) _).trans
  unfold prog
  simp only [pcount,pcount_mvL]
  gcongr
  exact draw_count .. 

theorem redOut_cap (p : PRF.Params) (ell s : ℕ) (F) (A : Machine 1) (w i : ℕ) (V) :
    redOut p ell s F A (min ell w) i V = redOut p ell s F A w i V := by
  by_cases h : w < ell
  · rw [Nat.min_eq_right h.le]
  · rw [Nat.min_eq_left (by omega)]
    simp [redOut,h]

theorem redLaw_via_machine (p : PRF.Params) (ell s : ℕ) (F) (t1 t2 : ℕ) (A : Machine 1) (V) :
    ((machine ell t1).run []).bind (fun w =>
      (NumberKit.expSampler (2^t2) t2).bind fun i => redOut p ell s F A w.length i V) =
      redLaw p ell s F t1 t2 A V := by
  rw [run_machine,PMF.bind_map,redLaw]
  congr 1
  funext j
  simp only [Function.comp_apply,unary,List.length_replicate,redOut_cap]

end Foundations.Cascade.LevelSample
