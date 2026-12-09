import Definitions.Def_Foundations_SubsetSumProjection
import Definitions.Def_Foundations_SubsetSumBallots
import Definitions.Def_Foundations_SubsetSumVerifyCost

/-! The decoder back end reconstructs and verifies every candidate on one
bounded machine. Input is a frame of predictor replies followed by the
target and the public weights, all supplied at runtime. -/
namespace Foundations.SubsetSumListMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Cslib.BitString Cslib.Crypto.GoldreichLevin Turing
open SubsetSumVerifyTape SubsetSumProjection

def reorder (h : ℕ) : Prog 4 := DHM.unframeN 1 0 h ⨾ NumberKit.moveN 0 1 h
def limit (w n k : ℕ) := 2*(n*(nonzeroSelectors k).length)+1+w+n*w
def middleLen (w n k : ℕ) := 2*(2^k*n)+1+w+n*w
noncomputable def middle (w n k : ℕ) := (reorder (2^k*n)).toMachine 0 0 (middleLen w n k)
noncomputable def machine (w n q k : ℕ) :=
  (Carry.onFirst (SubsetSumBallots.machine n k) (limit w n k)).andThenLin
    ((middle w n k).andThenLin (SubsetSumVerifyTape.machine w n q (2^k)))

theorem mid_law (w n k : ℕ) (u v : List Bool) (hu : u.length=2^k*n) (hv : v.length=w+n*w) :
    (middle w n k).run (MultiTapeTM.frame u ++ v) = PMF.pure (v++u) := by
  have hl : (reorder (2^k*n)).LoopFree := ⟨DHM.lf_unframeN ..,(NextBitHandler.moveFlags ..).1⟩
  have hc : (reorder (2^k*n)).CoinFree := by
    have h := DHM.cf_unframeN (1 : Fin 4) 0 (2^k*n)
    have g := NumberKit.coinFree_moveN (0 : Fin 4) 1 (2^k*n)
    simpa [reorder,CoinFree,coinFreeB] using And.intro h g
  rw [middle,run_toMachine _ (ElGamalM.wf_of_lf _ hl) _ _ _ _ (by simp [length_frame,middleLen,hu,hv]; omega),
    law_eq_run_of_coinFree _ hc,PMF.pure_map]
  simp only [reorder,run_seq,←hu]
  rw [DHM.run_unframeN (by decide : (1:Fin 4)≠0) u v _ (by simp [inputStore]),NumberKit.run_moveN (by decide)]
  simp [inputStore]

theorem law {w n q k : ℕ} [NeZero q] (hw : 2*q≤2^w) (a : Weights n q) (t : ZMod q)
    (P : List Bool → Bool) (masks : Fin k → BitString n) :
    let rs := List.ofFn (fun j => List.ofFn (masks j))
    (machine w n q k).run (MultiTapeTM.frame (SubsetSumBallots.ballots P n k rs).flatten ++
      (toBits w t.val ++ weights w a)) =
      PMF.pure (List.ofFn (checkCandidates (BitString.SubsetSum.hash a) t
        (candidateList (fun x => P (List.ofFn x)) masks))) := by
  intro rs
  let xs := candidateList (fun x => P (List.ofFn x)) masks
  let v := toBits w t.val ++ weights w a
  have hv : v.length=w+n*w := by simp [v,weights,List.length_flatten,Function.comp_def]
  have hxs : xs.length=2^k := length_candidateList ..
  have hb : (batch xs).length=2^k*n := by simp [batch,List.length_flatten,Function.comp_def,hxs]
  let vs := (SubsetSumBallots.ballots P n k rs).flatten
  have hvs : vs.length=n*(nonzeroSelectors k).length := by
    simp [vs,SubsetSumBallots.ballots,List.length_flatten,Function.comp_def,listSingles_eq_ofFn]
  have e : (Carry.onFirst (SubsetSumBallots.machine n k) (limit w n k)).run (MultiTapeTM.frame vs++v) =
      PMF.pure (MultiTapeTM.frame (batch xs)++v) := by
    rw [Carry.run_onFirst _ _ vs v (by simp [length_frame,hv,hvs,limit]; omega)]
    rw [SubsetSumBallots.law,PMF.pure_map]; rfl
  rw [machine,Machine.run_andThenLin,e,PMF.pure_bind,Machine.run_andThenLin,mid_law w n k _ _ hb hv,PMF.pure_bind,← hxs]
  exact SubsetSumVerifyTape.law hw a t xs

def budget (w n k : ℕ) :=
  let h := 2^k*n
  500000*(Carry.onFirstFactor (limit w n k)*SubsetSumBallots.budget n k)*
    (500000*NextBitForward.adapterBudget 4 (middleLen w n k) (5*h+2)*SubsetSumVerifyTape.budget w n (2^k))

theorem cost (w n q k : ℕ) : (machine w n q k).cost≤budget w n k := by
  let h := 2^k*n
  have hm : (middle w n k).cost ≤ NextBitForward.adapterBudget 4 (middleLen w n k) (5*h+2) :=
    NextBitForward.adapter_cost (reorder h) ⟨DHM.lf_unframeN ..,(NextBitHandler.moveFlags ..).1⟩ _ _ _ _
      (by simp only [reorder,pcount,DHM.pcount_unframeN,(NextBitHandler.moveFlags ..).2]; omega)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (SubsetSumBallots.cost ..))
  · exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (SubsetSumVerifyTape.cost ..))

end Foundations.SubsetSumListMachine
