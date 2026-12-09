import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Definitions.Def_Foundations_MachineKit
import SigabaNeoStd.Machines.Prog.Lookup

/-! The empirical threshold test of Boneh–Shoup, Theorem B.3. Tape 1 starts
with one more mark than the allowed number of ones. Each true input bit
removes one mark. The output bit says whether a mark remains. -/

namespace Foundations.BernoulliSamples

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib

def scan : ℕ → Prog 3
  | 0 => .ifBlank 1 (putW 2 [false]) (putW 2 [true])
  | n+1 => .seq (.ifBit 0 (.prim (.tail 1)) (.prim (.copy 1 1)))
      (.seq (.prim (.tail 0)) (scan n))

def testP (n cut : ℕ) : Prog 3 :=
  .seq (putW 1 (List.replicate (cut+1) true)) (scan n)

noncomputable def test (n cut : ℕ) := (testP n cut).toMachine 0 2 n

theorem scan_law (x : List Bool) (s : Store 3) (hx : s 0 = x) :
    (scan x.length).run s 2 = [decide (x.count true < (s 1).length)] := by
  induction x generalizing s with
  | nil =>
    simp only [List.length_nil,scan,run_ifBlank, List.count_nil]
    split <;> simp_all [run_putW,List.length_pos_iff]
  | cons b x ih =>
    simp only [List.length_cons,scan,run_seq,run_ifBit]
    cases b <;> simp [hx,run_prim,Prim.apply,ih, List.count_cons] <;>
      first | rfl | congr 2 <;> omega

theorem flags (n : ℕ) : (scan n).CoinFree ∧ (scan n).WF ∧ (scan n).LoopFree := by
  induction n with
  | zero => exact ⟨rfl, ⟨wf_putW ..,wf_putW ..⟩, ⟨loopFree_putW ..,loopFree_putW ..⟩⟩
  | succ n ih => exact ⟨ih.1,
      ⟨⟨trivial,trivial⟩,trivial,ih.2.1⟩,⟨⟨trivial,trivial⟩,trivial,ih.2.2⟩⟩

theorem run_test (x : List Bool) (cut : ℕ) :
    (test x.length cut).run x = PMF.pure [decide (x.count true ≤ cut)] := by
  let t := testP x.length cut
  have wf : t.WF := ⟨wf_putW ..,(flags _).2.1⟩
  have cf : t.CoinFree := by
    have a := coinFree_putW (k := 3) 1 (List.replicate (cut+1) true)
    have b := (flags x.length).1
    simpa only [t,testP,CoinFree,coinFreeB,Bool.and_eq_true] using And.intro a b
  rw [test,run_toMachine _ wf _ _ _ _ le_rfl,law_eq_run_of_coinFree _ cf,PMF.pure_map]
  simp [t,testP,run_seq,run_putW,scan_law,inputStore,Nat.lt_succ_iff]

theorem count_testP (n cut : ℕ) : (testP n cut).pcount = 4*n+cut+7 := by
  have h : (scan n).pcount = 4*n+5 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [scan,pcount,ih]; omega
  simp [testP,pcount,h]; omega

theorem test_states (n cut : ℕ) : (testP n cut).size+4 = 109*n+60*cut+293 := by
  have prep (w : List Bool) : (putW (k := 3) 1 w).size = 60*w.length+36 := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [putW,size,Prim.pad,ih]; omega
  have hs : (scan n).size = 109*n+193 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [scan,size,Prim.pad,ih]; omega
  simp [testP,size,prep,hs]; omega

theorem test_cost (n cut : ℕ) :
    let q := 4*n+cut+7
    let states := (testP n cut).size+4
    (test n cut).cost ≤ 2*n+2 + q*(2*(n+q)+5) + (2*(n+q)+2) +
      6*states*3^3*3^0*Machine.entryBits 3 states 0 := by
  have hf : (testP n cut).LoopFree := ⟨loopFree_putW ..,(flags n).2.2⟩
  have ht := timeBound_le_pcount _ hf n
  have hl := lenBound_le_pcount _ hf n
  rw [count_testP] at ht hl
  simp only [test,cost_toMachine,totalTime]
  omega

theorem count_ofFn {n : ℕ} (w : Fin n → Bool) :
    ((List.ofFn w).count true : ℝ) = ∑ i, (if w i then 1 else 0 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases h : w 0 <;> simp [List.count_cons,h,ih,add_comm]

theorem accept_law {n : ℕ} (μ : PMF (Fin n → Bool)) (t : ℝ) (ht : 0 ≤ t) :
    (test n ⌊t⌋₊).acceptProb (μ.map List.ofFn) =
      prob μ (fun w => (∑ i, (if w i then 1 else 0 : ℝ)) ≤ t) := by
  classical
  let A := test n ⌊t⌋₊
  let B := fun w : Fin n → Bool => [decide ((∑ i, (if w i then 1 else 0 : ℝ)) ≤ t)]
  have hr (w : Fin n → Bool) : A.run (List.ofFn w) = PMF.pure (B w) := by
    have law := run_test (List.ofFn w) ⌊t⌋₊
    rw [List.length_ofFn] at law
    rw [show A = _ from rfl,law]
    simp only [B, ← count_ofFn,Nat.le_floor_iff ht]
  unfold SigabaNeo.Machine.acceptProb
  rw [PMF.bind_map]
  change (((μ.bind (fun w => A.run (List.ofFn w))) [true]).toReal) = _
  simp_rw [hr]
  change ((μ.map B) [true]).toReal = _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  unfold prob
  congr 2
  ext w
  simp [B]

open Cslib.Probability.PMF

theorem gap_law (n : ℕ) (p ε : ℝ) (hε : 0 < ε) (he : ε ≤ 3/10)
    (hp : 0 < p) (hn : 4 ≤ n*p*ε^2)
    (X Y : Fin n → PMF Bool) (hX : ∀ i, (X i true).toReal = p)
    (hY : ∀ i, (Y i true).toReal = (1+2*ε)*p) :
    let accepts := fun w : Fin n → Bool => (∑ i, (if w i then 1 else 0 : ℝ)) ≤ (1+ε)*(n*p)
    1/2 < prob (pi X) accepts - prob (pi Y) accepts := by
  classical
  let score := fun (_ : Fin n) (b : Bool) => if b then (1:ℝ) else 0
  have hs (i : Fin n) (b : Bool) : score i b ∈ Set.Icc 0 1 := by cases b <;> simp [score]
  have hx : (∑ i, ∑ b, (X i b).toReal * score i b) = n*p := by simp [score,hX]
  have hy : (∑ i, ∑ b, (Y i b).toReal * score i b) = (n*p)*(1+2*ε) := by
    simp [score,hY]; ring
  have up := pi_sum_ge_one_add_mul X score (fun i b _ => hs i b) hx.le hε.le
  have hd : 0 < 1+2*ε := by linarith
  have lo := pi_sum_le_one_sub_mul Y score (fun i b _ => hs i b) hy.ge
    (div_nonneg hε.le hd.le)
  have mean : (1 - ε/(1+2*ε))*(n*p*(1+2*ε)) = (1+ε)*(n*p) := by field_simp; ring
  rw [mean] at lo
  have e1 : 5/3 ≤ ε^2*(n*p)/(2+ε) := by
    apply (le_div_iff₀ (by linarith)).2
    nlinarith
  have e2 : 5/4 ≤ (ε/(1+2*ε))^2*(n*p*(1+2*ε))/2 := by
    rw [show (ε/(1+2*ε))^2*(n*p*(1+2*ε))/2 = n*p*ε^2/(2*(1+2*ε)) by field_simp]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  have a : Real.exp (-(5/3:ℝ)) < 1/5 := by
    rw [Real.exp_neg,inv_lt_comm₀ (by positivity) (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/3) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at this ⊢
    linarith
  have b : Real.exp (-(5/4:ℝ)) < 3/10 := by
    rw [Real.exp_neg]
    apply (inv_lt_comm₀ (by positivity) (by norm_num)).2
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/4) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at this ⊢
    linarith
  let E : Set (Fin n → Bool) := {w | (∑ i, score i (w i)) ≤ (1+ε)*(n*p)}
  have mono : Eᶜ ⊆ {w | (1+ε)*(n*p) ≤ ∑ i, score i (w i)} :=
    by
      intro w hw
      change ¬ (∑ i, score i (w i)) ≤ (1+ε)*(n*p) at hw
      exact le_of_lt (lt_of_not_ge hw)
  have badX := (toOuterMeasure_toReal_mono (pi X) mono).trans_lt
    (up.trans_lt ((Real.exp_le_exp.mpr (neg_le_neg e1)).trans_lt a))
  have badY := lo.trans_lt ((Real.exp_le_exp.mpr (neg_le_neg e2)).trans_lt b)
  have compl := toOuterMeasure_toReal_add_compl (pi X) E
  change 1/2 < ((pi X).toOuterMeasure E).toReal - ((pi Y).toOuterMeasure E).toReal
  change ((pi Y).toOuterMeasure E).toReal < 3/10 at badY
  linarith

end Foundations.BernoulliSamples
