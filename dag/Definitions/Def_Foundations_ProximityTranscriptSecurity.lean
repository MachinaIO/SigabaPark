import Definitions.Def_Foundations_ProximityAffineTape
import Definitions.Def_Foundations_PRFOutputBlocksReduction
import Definitions.Def_Foundations_ProximityMaskBias

/-! Binary-PRF realization of the server view in Figure 4.17 and (4.46).
Each fresh label supplies two equally long binary chunks. All bounds hold for
each multiplier vector, hence also for every independent sampler of that vector. -/
namespace Foundations.ProximityTranscriptSecurity
open SigabaNeo Cslib Probability.PMF PRFOutputBlocks ProximityAffineTape

def offset {P t : ℕ} (a b r : Fin t → ZMod P) (j : Fin (2*t)) : ZMod P :=
  let i : Fin t := ⟨j.val/2,by omega⟩
  if j.val%2=0 then a i else r i*(b i-a i)

private theorem shift {P t : ℕ} [Fact P.Prime] (w : ℕ) (a b r : Fin t → ZMod P)
    (m : Fin (2*t) → ZMod P) :
    rawView w 0 0 r (m + offset a b r) = rawView w a b r m := by
  have hl (i : Fin t) : offset a b r (left i) = a i := by simp [offset,left]
  have hr (i : Fin t) : offset a b r (right i) = r i*(b i-a i) := by
    have he : (⟨(2*i.val+1)/2,by omega⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
    simp [offset,right,Nat.add_mod,he]
  unfold rawView
  congr 1
  congr 1
  apply congrArg List.ofFn
  funext i
  have h : ProximityComparison.server 0 0 (r i,(m+offset a b r) (left i),(m+offset a b r) (right i)) =
      ProximityComparison.server (a i) (b i) (r i,m (left i),m (right i)) := by
    simp only [ProximityComparison.server,Pi.add_apply,hl,hr,zero_add,Prod.mk.injEq,true_and]
    constructor <;> ring
  simp only [Pi.zero_apply,h]

noncomputable def simulator {P t : ℕ} [Fact P.Prime] (w : ℕ) (r : Fin t → ZMod P) :=
  (uniformOfFintype (Fin (2*t) → ZMod P)).map (rawView w 0 0 r)

private theorem perfect {P t : ℕ} [Fact P.Prime] (w : ℕ) (a b r : Fin t → ZMod P) :
    (uniformOfFintype (Fin (2*t) → ZMod P)).map (rawView w a b r) = simulator w r := by
  let E := Equiv.addRight (offset a b r)
  unfold simulator
  conv_rhs => rw [← uniformOfFintype_map_equiv E,PMF.map_comp]
  congr 1
  funext m
  exact (shift w a b r m).symm

private theorem statistical (P h n : ℕ) [Fact P.Prime] :
    dist (LinearSigma.draws P h n) (uniformOfFintype (Fin n → ZMod P)) ≤
      n*(((2^h % P : ℕ) : ℝ)/(2:ℝ)^h) := by
  have exactDraw : LinearSigma.draws P h n = iid (LinearSigma.draw P h) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [LinearSigma.draws,iid,ih]
  rw [exactDraw,← iid_uniformOfFintype]
  exact (dist_iid_le ..).trans (mul_le_mul_of_nonneg_left
    (by simpa [LinearSigma.draw] using dist_map_natCast_uniformOfFintype_le (2^h) P) (Nat.cast_nonneg n))

private theorem ideal_law (Q : PRG.Params) {P t : ℕ} [Fact P.Prime] (w h : ℕ)
    (a b r : Fin t → ZMod P) (hw : 2*P ≤ 2^w) (hl : Q.outLen=h*(2*t)) :
    (PRG.idealInstance Q).bind (machine Q w h (2*t) (forms a b r)).run =
      (LinearSigma.draws P h (2*t)).map (rawView w a b r) := by
  rw [PRG.idealInstance,PMF.bind_map,← LinearSigma.unpack_uniform,PMF.map_comp,← PMF.bind_pure_comp]
  unfold uniformWord
  conv_rhs => rw [← hl]
  apply bind_congr_on_support
  intro z hz
  simp only [Function.comp_apply]
  rw [ProximityAffineTape.run _ _ _ _ _ hw _ (BitString.length_of_mem_support_uniformList hz) hl,
    words_eq]

theorem native (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (P t h w : ℕ) [Fact P.Prime]
    (e : Fin t ↪ (Fin p.inLen → Bool)) (a b r : Fin t → ZMod P)
    (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s*Reduction.factor s p t e ≤ 2^p.secBits)
    (hw : 2*P ≤ 2^w) (hl : p.outLen=2*h) (A : Machine) :
    let Q := params s p t
    let cs := forms a b r
    let M := machine Q w h (2*t) cs
    let g := Generator.impl s p I t e
    M.cost ≤ budget Q w h (2*t) (4*t) ∧
    |A.acceptProb ((PRG.realInstance Q g).bind M.run) - A.acceptProb (simulator w r)| ≤
      Real.sqrt ((500000*(budget Q w h (2*t) (4*t) : ℝ)*A.cost)/2^s) +
      (2*t : ℕ)*(((2^h % P : ℕ):ℝ)/(2:ℝ)^h) := by
  let Q := params s p t
  let cs := forms a b r
  let M := machine Q w h (2*t) cs
  let g := Generator.impl s p I t e
  have hlen : cs.length=4*t := by
    simp [cs,forms,List.length_flatten,List.map_ofFn,Function.comp_def ]
    ring
  have hm : M.cost ≤ budget Q w h (2*t) (4*t) := hlen ▸ cost Q w h (2*t) cs
  refine ⟨hm,?_⟩
  have hc : (M.andThenLin A).cost ≤ 500000*budget Q w h (2*t) (4*t)*A.cost :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have sec := Reduction.secure s p I t e hf hs hbits (M.andThenLin A)
  unfold IndistBits at sec
  rw [Machine.acceptProb_andThenLin,Machine.acceptProb_andThenLin] at sec
  let R := A.acceptProb ((PRG.realInstance Q g).bind M.run)
  let J := A.acceptProb ((PRG.idealInstance Q).bind M.run)
  have hb : (R-J)^2 ≤ (500000*(budget Q w h (2*t) (4*t):ℝ)*A.cost)/2^s := by
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact sec.trans (by exact_mod_cast hc)
  have hh := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq_eq_abs] at hh
  have hi : |J-A.acceptProb (simulator w r)| ≤ (2*t : ℕ)*(((2^h%P:ℕ):ℝ)/(2:ℝ)^h) := by
    dsimp only [J,M,cs]
    rw [ideal_law _ _ _ _ _ _ hw (by simp [Q,params,hl];ring),← perfect w a b r]
    exact (FiniteDist.machine_bound _ _ _ A).trans (statistical ..)
  exact (abs_sub_le R J _).trans (add_le_add hh hi)


/-- Security for the entire experiment after Bob samples an arbitrary independent
multiplier vector, including the concrete bounded sampler. -/
theorem average (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (P t h w : ℕ) [Fact P.Prime]
    (e : Fin t ↪ (Fin p.inLen → Bool)) (a b : Fin t → ZMod P)
    (μ : PMF (Fin t → ZMod P)) (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s*Reduction.factor s p t e ≤ 2^p.secBits)
    (hw : 2*P ≤ 2^w) (hl : p.outLen=2*h) (A : Machine) :
    let Q := params s p t
    let g := Generator.impl s p I t e
    |A.acceptProb (μ.bind (fun r => (PRG.realInstance Q g).bind
       (machine Q w h (2*t) (forms a b r)).run)) -
      A.acceptProb (μ.bind (simulator w))| ≤
      Real.sqrt ((500000*(budget Q w h (2*t) (4*t) : ℝ)*A.cost)/2^s) +
      (2*t : ℕ)*(((2^h % P : ℕ):ℝ)/(2:ℝ)^h) := by
  dsimp only
  have avg (f : (Fin t → ZMod P) → PMF (List Bool)) :
      A.acceptProb (μ.bind f) = ∑ r, (μ r).toReal * A.acceptProb (f r) := by
    unfold Machine.acceptProb
    rw [PMF.bind_bind,bind_apply_toReal]
  rw [avg,avg,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simp_rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  apply le_trans (Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
    (native s p I P t h w e a b r hf hs hbits hw hl A).2 ENNReal.toReal_nonneg))
  rw [← Finset.sum_mul,sum_toReal,one_mul]

end Foundations.ProximityTranscriptSecurity
