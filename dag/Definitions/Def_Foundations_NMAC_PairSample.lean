import Definitions.Def_Foundations_NMAC_PairSelect
import Definitions.Def_Foundations_Lamport_Reduction
import Definitions.Def_Foundations_NMAC_PairQueries

/-! # Sampling two NMAC table positions with fair coins -/

namespace Foundations.NMAC.PairSelect
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open Foundations.ElGamalM Foundations.GlueP Foundations.GGMHM
open SigabaNeo.Lattices.Algo (val)

/-- Draw the low-weight bit and append its unary contribution to tape r. -/
def bitP (r : Fin 42) (k : ℕ) : Prog 42 :=
  .coin 8 ⨾ .ifBit 8 (NumberKit.emitW r (unary (2^k))) (Prog.nop r) ⨾ .prim (.clear 8)

def addUnary (s : Store 42) (r : Fin 42) (v : ℕ) : Store 42 :=
  Function.update s r (s r ++ unary v)

theorem law_bitP (s : Store 42) (r : Fin 42) (k : ℕ) (hr : r ≠ 8) (hs : s 8 = []) :
    law (bitP r k) s = (Probability.PMF.uniformOfFintype Bool).map fun b =>
      addUnary s r (if b then 2^k else 0) := by
  rw [bitP,law_seq,GlueP.law_coin',PMF.bind_map,← PMF.bind_pure_comp]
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

def draw (r : Fin 42) (k : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop r
  | m+1 => bitP r k ⨾ draw r (k+1) m

theorem law_draw (r : Fin 42) (hr : r ≠ 8) (m k : ℕ) (s : Store 42) (hs : s 8 = []) :
    law (draw r k m) s = (uniformWord m).map fun w => addUnary s r (2^k * val w) := by
  induction m generalizing k s with
  | zero =>
    rw [draw,law_eq_run_of_coinFree (Prog.nop r) rfl,run_nop,show uniformWord 0 = PMF.pure [] from
      BitString.uniformList_zero,PMF.pure_map]
    simp [addUnary,unary,val]
  | succ m ih =>
    rw [draw,law_seq,law_bitP _ _ _ hr hs,PMF.bind_map,
      show uniformWord (m+1) = _ from BitString.uniformList_succ m,PMF.map_bind]
    congr 1
    funext b
    simp only [Function.comp_apply]
    rw [ih _ _ (by simp [addUnary,Function.update_apply,Ne.symm hr,hs]),PMF.map_comp]
    congr 1
    funext w
    simp only [Function.comp_apply,addUnary,Function.update_self,Function.update_idem,
      List.append_assoc,unary,List.replicate_append_replicate,SigabaNeo.Lattices.Algo.val_cons]
    congr 2 <;> cases b <;> simp [pow_succ] <;> ring

theorem law_draw_exp (r : Fin 42) (hr : r ≠ 8) (t : ℕ) (s : Store 42) (hs : s 8 = []) :
    law (draw r 0 t) s = (NumberKit.expSampler (2^t) t).map (addUnary s r) := by
  rw [law_draw _ hr _ _ _ hs,← PMF.bind_pure_comp,← PMF.bind_pure_comp,← LamportR.bind_coins]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hv := SigabaNeo.Lattices.Algo.val_lt w
  rw [BitString.length_of_mem_support_uniformList hw] at hv
  simp [Nat.mod_eq_of_lt hv]

theorem draw_lf (r : Fin 42) (t k : ℕ) : (draw r k t).LoopFree := by
  induction t generalizing k with
  | zero => trivial
  | succ t ih => exact ⟨⟨trivial,⟨DHM.lf_emitW ..,trivial⟩,trivial⟩,ih _⟩

theorem draw_count (r : Fin 42) (t k : ℕ) :
    pcount (draw r k t) + 2^k = 2^(k+t) + 5*t + 1 := by
  induction t generalizing k with
  | zero => simp [draw,Prog.nop,pcount,Nat.add_comm]
  | succ t ih =>
    have h := ih (k+1)
    simp only [draw,bitP,Prog.nop,pcount,DHM.pcount_emitW,unary,List.length_replicate]
    rw [show k+(t+1) = k+1+t by omega,pow_succ] at *
    omega

def sampleP (B t : ℕ) : Prog 42 :=
  .prim (.copy 2 0) ⨾ draw 1 0 t ⨾ draw 3 0 t ⨾ selectP B (2^t)

noncomputable def sampleM (B t N : ℕ) : Machine := pM (sampleP B t) N

theorem sampleP_lf (B t : ℕ) : (sampleP B t).LoopFree :=
  ⟨trivial, draw_lf .., draw_lf .., selectP_lf ..⟩

theorem run_sampleM (B t N : ℕ) (ws : List (List Bool)) (hN : (encodeTuple ws).length ≤ N)
    (hw : ∀ w ∈ ws, w.length < B) :
    (sampleM B t N).run (encodeTuple ws) =
      (NumberKit.expSampler (2^t) t).bind fun i =>
        (NumberKit.expSampler (2^t) t).map fun j => pairWord ws i j := by
  rw [sampleM,run_pM_law _ (sampleP_lf ..) _ _ hN,sampleP,law_seq,law_prim,PMF.pure_bind,
    law_seq,law_draw_exp _ (by decide) _ _ (by simp [Prim.apply,inputStore]),PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro i hi
  simp only [Function.comp_apply]
  rw [law_seq,law_draw_exp _ (by decide) _ _ (by simp [addUnary,Prim.apply,inputStore,Function.update_apply]),
    PMF.bind_map,PMF.map_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  simp only [Function.comp_apply]
  rw [law_eq_run_of_coinFree _ (selectP_cf ..),PMF.pure_map]
  congr 1
  have hlt (v : ℕ) (hv : v ∈ (NumberKit.expSampler (2^t) t).support) : v ≤ 2^t := by
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    exact (Nat.mod_lt _ (Nat.two_pow_pos t)).le
  apply run_selectP _ _ _ ws i j (hlt i hi) (hlt j hj) _ _ _ _ hw
  all_goals simp [Ready,addUnary,Prim.apply,inputStore,Function.update_apply]

theorem cost_sampleM (B t N : ℕ) : (sampleM B t N).cost ≤
    KM*(N+(1+2*(2^t+5*t)+(2*((2^t)*(8*B+9)+1)+26*B+17))+1)^2 := by
  apply (cost_pM_le _ (sampleP_lf B t) N).trans
  have h1 := draw_count 1 t 0
  have h3 := draw_count 3 t 0
  simp only [pow_zero,Nat.zero_add] at h1 h3
  simp only [sampleP,pcount,selectP_count]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

end Foundations.NMAC.PairSelect
