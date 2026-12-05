import Definitions.Def_Foundations_GeneralLamportRedUniform

/-! End-to-end one-time security for the explicit, single-seed general
Lamport signature scheme under a costed nonempty encoding and quantitative
security of the underlying PRF and one-way function. -/
namespace Foundations.GeneralLamport.Native.Clocked
open SigabaNeo Cslib
open scoped ENNReal

noncomputable def game (a : Config) (A : Machine 1) (j : Position.Idx a) :=
  IterOneWay.iowExp (Lamport.owParams a.level a.p.outLen) a.g (inverter a A j)

theorem reduction (a : Config) (A : Machine 1) :
    Hybrid.ideal a A true≤∑ j : Position.Idx a,game a A j true :=
  (RedGain.bound a A).trans (Finset.sum_le_sum (fun j _ => RedInvert.game_le a A j))

theorem concrete (a : Config) (A : Machine 1) :
    prob (Signature.forgeExp a.q a.impl (some 1) A) (Signature.Wins a.q) ≤
      (∑ j : Position.Idx a,(game a A j true).toReal)+prfAdvantage a A := by
  classical
  let μ := Signature.forgeExp a.q a.impl (some 1) A
  have hbit : (μ.map (outcomeBit a.q)) true = μ.toOuterMeasure {o | Signature.Wins a.q o} := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    congr 1;ext o;simp [outcomeBit]
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => PMF.apply_ne_top _ _)) (reduction a A)
  rw [ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top _ _)] at h
  unfold prfAdvantage
  rw [Hybrid.real_world,Hybrid.ideal_world]
  change (μ.toOuterMeasure {o | Signature.Wins a.q o}).toReal ≤
    _+|((μ.map (outcomeBit a.q)) true).toReal-(Hybrid.ideal a A true).toReal|
  rw [hbit]
  linarith [le_abs_self ((μ.toOuterMeasure {o | Signature.Wins a.q o}).toReal-(Hybrid.ideal a A true).toReal)]

private theorem linearize {k d c : ℝ} (h : 4*k^2*d^2≤c) (hc : 1≤c) : 2*k*d≤c := by
  apply le_of_sq_le_sq _ (by linarith : 0≤c)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0≤c by linarith)]

theorem secure_uniform : ∃ C d : ℕ,∀ a : Config,
    PRF.Secure a.p a.I →
    IterOneWay.OneWayOnIterates (Lamport.owParams a.level a.p.outLen) a.g →
    4*((2:ℝ)^a.q.secBits)^2*(C*(a.resources.size+1)^d : ℕ) ≤ 2^a.p.secBits →
    2*(2:ℝ)^a.q.secBits*a.ids.length*(C*(a.resources.size+1)^d : ℕ) ≤ 2^a.level →
    Signature.QTimeSecure 1 a.q a.impl := by
  obtain ⟨C₀,e,bounds⟩ := uniform
  refine ⟨C₀,e,fun a hp ho hP hO => ?_⟩
  let F := C₀*(a.resources.size+1)^e
  let G := F
  intro A
  let K := (2:ℝ)^a.q.secBits
  have hk : 0<K := by dsimp [K];positivity
  have hp' : 4*K^2*F≤(2:ℝ)^a.p.secBits := hP
  have ho' : 2*K*a.ids.length*G≤(2:ℝ)^a.level := hO
  let d := prfAdvantage a A
  have hd : 0≤d := abs_nonneg _
  let C := RedDistinguish.processor a A
  have ht := RedDistinguish.table_law a A
  have hc : (Ports.prf a C).cost≤F*A.cost := (bounds a A).1
  have hsq := hp (Ports.prf a C)
  unfold IndistBits at hsq
  have hz : d^2 = (outputsOne (PRF.prfExp a.p (PRF.realFun a.p a.I) (Ports.prf a C))-
    outputsOne (PRF.prfExp a.p (PRF.idealFun a.p) (Ports.prf a C)))^2 := by dsimp only [d];rw [Ports.prf_gap a A C ht,sq_abs]
  rw [← hz] at hsq
  have hc' : ((Ports.prf a C).cost:ℝ)≤F*(A.cost:ℝ) := by exact_mod_cast hc
  have one : (1:ℝ)≤A.cost := by exact_mod_cast Machine.one_le_cost A
  have posF : (0:ℝ)<F := by
    have := Machine.one_le_cost (Ports.prf a C)
    by_contra! h;have h₀ : F=0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg F))
    simp [h₀] at hc;omega
  have hs : 4*K^2*d^2≤(A.cost:ℝ) := by
    apply (mul_le_mul_iff_right₀ posF).mp
    calc _ = (4*K^2*F)*d^2 := by ring
         _ ≤ (F:ℝ)*A.cost := (mul_le_mul_of_nonneg_right hp' (sq_nonneg d)).trans (hsq.trans hc')
         _ = _ := by ring
  have hpd := linearize hs one
  let g := fun j : Position.Idx a => (game a A j true).toReal
  have single (j : Position.Idx a) : (2:ℝ)^a.level*g j≤G*(A.cost:ℝ) := by
    have hcost := (bounds a A).2 j
    have h := ho (inverter a A j)
    unfold WinBits prob at h
    have eq : {x : Bool | x=true}=({true}:Set Bool) := rfl
    rw [eq,PMF.toOuterMeasure_apply_singleton] at h
    exact h.trans (by exact_mod_cast hcost)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => single j)
  rw [← Finset.mul_sum] at sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have hsum : 2*K*(∑ j,g j)≤(A.cost:ℝ) := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^a.level)).mp
    calc _ = 2*K*(2^a.level*∑ j,g j) := by ring
         _ ≤ 2*K*((a.ids.length:ℝ)*(G*(A.cost:ℝ))) := mul_le_mul_of_nonneg_left sum (by positivity)
         _ = (2*K*a.ids.length*G)*(A.cost:ℝ) := by ring
         _ ≤ (2:ℝ)^a.level*(A.cost:ℝ) := mul_le_mul_of_nonneg_right ho' (Nat.cast_nonneg _)
  have h := mul_le_mul_of_nonneg_left (concrete a A) hk.le
  change K*_≤_
  change K*_≤K*((∑ j,g j)+d) at h
  linarith

end Foundations.GeneralLamport.Native.Clocked
