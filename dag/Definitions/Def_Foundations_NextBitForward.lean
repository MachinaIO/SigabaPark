import Definitions.Def_Foundations_NextBitInline
import Definitions.Def_Foundations_NextBitEnds
import Definitions.Def_Foundations_StreamCipher_Reduction

/-! A distinguisher for the generated word that evaluates an adaptive next-bit
predictor and returns the outcome of its prediction experiment. -/
namespace Foundations.NextBitForward
open SigabaNeo SigabaNeo.Inline Cslib Cslib.Probability.PMF Turing NextBitHandler AdaptiveNextBit

def width (p : PRG.Params) (A : Machine 1) := A.time+2+2*(p.outLen+2)
noncomputable def test (p : PRG.Params) (A : Machine 1) :=
  (pre p).andThenLin ((inlined p A).andThenLin (post p.outLen (width p A)))

theorem run_test (p : PRG.Params) (hl : 0<p.outLen) (A : Machine 1) (w : List Bool) (hw : w.length=p.outLen) :
    (test p A).run (PRG.challengeWord p w) =
      (A.runWith (PRG.predOracle p w) (PRG.paramsWord p) none).map (fun z => [bitWin w z]) := by
  rw [test,Machine.run_andThenLin,pre_law p w hw hl,PMF.pure_bind,Machine.run_andThenLin,inlined_law p w hw,PMF.bind_map]
  conv_rhs => rw [PMF.map]
  apply bind_congr_on_support
  rintro ⟨o,st⟩ hz
  have ho := StreamCipher.length_output_le A _ _ _ _ hz
  let b := w.getD (st.getD 0) false
  obtain ⟨u,hu,hs⟩ : ∃ u : List Bool, u.length+1=p.outLen+2 ∧ stateWord w st=u++[b] := by
    cases st with
    | none => exact ⟨false::w,by simp [hw],by cases w <;> rfl⟩
    | some i => exact ⟨true::List.replicate w.length false,by simp [hw],rfl⟩
  have hn : (pairOut o (u++[b])).length ≤ width p A := by
    change o.length ≤ A.time at ho
    simp [pairOut,dbl,List.length_flatMap,Function.comp_def,width]; omega
  change (post p.outLen (width p A)).run (pairOut o (stateWord w st)) = _
  rw [hs,post_law _ _ _ _ _ hu hn]
  simp only [Function.comp_apply,bitWin,PRG.predWins,b]
  by_cases h : (o = [true]) = (w.getD (st.getD 0) false = true) <;> simp [h]

noncomputable def wins (p : PRG.Params) (A : Machine 1) (μ : PMF (List Bool)) :=
  μ.bind fun w => (A.runWith (PRG.predOracle p w) (PRG.paramsWord p) none).map (bitWin w)

theorem measure (p : PRG.Params) (hl : 0<p.outLen) (A : Machine 1) (μ : PMF (List Bool))
    (hμ : ∀ w ∈ μ.support, w.length=p.outLen) :
    (test p A).acceptProb (μ.map (PRG.challengeWord p)) = (wins p A μ true).toReal := by
  have eq : (μ.map (PRG.challengeWord p)).bind (test p A).run = (wins p A μ).map (fun b => [b]) := by
    rw [PMF.bind_map,wins,PMF.map_bind]
    apply bind_congr_on_support
    intro w hw
    simp only [Function.comp_apply,PMF.map_comp]
    exact run_test p hl A w (hμ w hw)
  unfold Machine.acceptProb
  rw [eq]
  simp [PMF.map_apply]

theorem real_law (p : PRG.Params) (im : Impl PRG.sig) (hl : 0<p.outLen) (hf : PRG.WellFormed p im)
    (A : Machine 1) : (test p A).acceptProb (PRG.realInstance p im) = PRG.predWinProb p im A := by
  classical
  have eq : PRG.realInstance p im = (ModuloChallenge.words p im).map (PRG.challengeWord p) := by
    simp [PRG.realInstance,ModuloChallenge.words,PMF.map_bind]
  rw [eq,measure p hl A _ (by
    intro w hw; obtain ⟨s,hs,hw⟩ := (PMF.mem_support_bind_iff ..).mp hw
    exact hf s (BitString.length_of_mem_support_uniformList hs) w hw)]
  have he : wins p A (ModuloChallenge.words p im) = (PRG.predExp p im A).map (fun z => bitWin z.1 z.2) := by
    simp [wins,PRG.predExp,ModuloChallenge.words,PMF.bind_bind,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rw [he,PRG.predWinProb,prob,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  congr 2
  ext z
  simp [bitWin]

theorem ideal_law (p : PRG.Params) (hl : 0<p.outLen) (A : Machine 1) :
    (test p A).acceptProb (PRG.idealInstance p) = 1/2 := by
  rw [PRG.idealInstance,measure p hl A _ (fun _ hw => BitString.length_of_mem_support_uniformList hw)]
  have e : wins p A (uniformWord p.outLen) = uniformGame p (A.machine.runOracle A.time (PRG.paramsWord p)) := by
    unfold wins
    change ((uniformOfFintype _).map List.ofFn).bind _ = _
    rw [PMF.bind_map]; rfl
  rw [e,fair p hl]; simp

open SigabaNeo.Tape SigabaNeo.Tape.Prog

def adapterBudget (k n c : ℕ) :=
  let s := 60*c+4
  2*n+2+c*(2*(n+c)+5)+(2*(n+c)+2)+6*s*3^k*Machine.entryBits k s 0

theorem adapter_cost {k : ℕ} (P : Prog k) (hl : P.LoopFree) (i j : Fin k) (n c : ℕ)
    (hc : P.pcount ≤ c) : (P.toMachine i j n).cost ≤ adapterBudget k n c := by
  have hs : P.size+4 ≤ 60*c+4 := by have := DHM.size_le_of_loopFree hl; omega
  have he : Machine.entryBits k (P.size+4) 0 ≤ Machine.entryBits k (60*c+4) 0 := by
    have := Nat.size_le_size hs; simp only [Machine.entryBits] at *; omega
  have ht := timeBound_le_pcount P hl n
  have hlen := lenBound_le_pcount P hl n
  simp only [cost_toMachine,totalTime,pow_zero,Nat.mul_one,adapterBudget]
  gcongr <;> first | exact he | exact hs | exact hlen.trans (by omega) | exact ht.trans (by gcongr)

def preCount (p : PRG.Params) := ModuloChallenge.prefixLen p+3*p.outLen+8
def postCount (L n : ℕ) := 2*(L+2)+3*n+20

noncomputable def budget (p : PRG.Params) (A : Machine 1) :=
  let L := p.outLen
  500000 * adapterBudget 5 (ModuloChallenge.inputLen p) (preCount p) *
    (500000*(initFactor (routine L A) (clock L A) L (PRG.paramsWord p).length (L+2)*A.cost)*
      adapterBudget 8 (width p A) (postCount L (width p A)))

theorem test_cost (p : PRG.Params) (A : Machine 1) : (test p A).cost ≤ budget p A := by
  have hp : (pre p).cost ≤ adapterBudget 5 (ModuloChallenge.inputLen p) (preCount p) :=
    adapter_cost _ (preFlags _).1 _ _ _ _ (by simp [preP,pcount,DHM.pcount_dropN,DHM.pcount_unframeN,preCount]; omega)
  have hq : (post p.outLen (width p A)).cost ≤ adapterBudget 8 (width p A) (postCount p.outLen (width p A)) :=
    adapter_cost _ (postFlags ..).1 _ _ _ _ (by
      simp only [postP,pcount,DHM.pcount_dropN,(lastFlags _).2.2,pcount_putW,List.length_cons,List.length_nil,postCount]; omega)
  have hi := A.cost_inlineOracleInit_le (routine p.outLen A) (PRG.paramsWord p) (p.outLen+2) (clock p.outLen A) p.outLen
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hq

theorem secure (p : PRG.Params) (im : Impl PRG.sig) (hl : 0<p.outLen) (hf : PRG.WellFormed p im)
    (hs : PRG.Secure p im) (A : Machine 1) :
    IndistBits p.secBits (budget p A) (PRG.predWinProb p im A) (1/2) := by
  have h := hs (test p A)
  rw [real_law p im hl hf,ideal_law p hl] at h
  exact h.trans (by exact_mod_cast test_cost p A)

end Foundations.NextBitForward
