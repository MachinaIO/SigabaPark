import Definitions.Def_Foundations_RSARevealAcceptedMass
/-! # Exact completion correction for a semantic RSA strategy on native blinder draws
For a unit challenge, every accepted table has the same native-to-ideal
weight ratio. The identity holds before division, so it also covers zero
retries and the empty table. The payoff is the typed adaptive reveal strategy. -/
namespace Foundations.RSARevealStrategyRates
open SigabaNeo Cslib Cslib.Probability.PMF RevealInversion RSARevealRange RSARevealResidues
open RSARevealTableLaw RSARevealExperiment
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
noncomputable def nativeWeight (w e b T : ℕ) (u : (ZMod n)ˣ) (a : ZMod n) : ℝ :=
  ((((RSARevealRetryMachine.machine w e b T).run (RSABlinderTrial.input w n (u:ZMod n).val)).map
    RSARevealRetryMachine.decode) (some a.val)).toReal
noncomputable def fair (w e b T : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool)
    (A : Strategy I (ZMod n) (ZMod n)) (t : ℕ) : ℝ :=
  ∑ z : Accepted e b hb y m,(∏ i,nativeWeight w e b T (if m i then y else 1) (z.val i))*score e A t (y:ZMod n) m z.val
theorem correction (w e b T : ℕ) (hn : 1<n) (hw : n<2^w) (pos : 0<b) (hb : b<n)
    (y : (ZMod n)ˣ) (m : I → Bool) (A : Strategy I (ZMod n) (ZMod n)) (t : ℕ)
    (perm : Function.Bijective (fun z : ZMod n=>z^e)) :
    fair w e b T hb y m A t * (1-(1-(b:ℝ)/n)^T)^Fintype.card I =
      RSARevealFixedMask.fixed e b T hb A t (y:ZMod n) m * (1-(1-(b:ℝ)/(2:ℝ)^w)^T)^Fintype.card I := by
  classical
  have hy : IsUnit (y:ZMod n):=y.isUnit
  have unit : hy.unit=y:=Units.ext hy.unit_spec
  rw [fair,RSARevealFixedMask.fixed,dif_pos hy,unit,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [mass,RSARevealTableClock.table,pi_apply,ENNReal.toReal_prod]
  have per (i : I) :
      nativeWeight w e b T (if m i then y else 1) (z.val i)*(1-(1-(b:ℝ)/n)^T)=
      ((RSARevealTableClock.draw e b T hb (if m i then y else 1)) (some (z.val i))).toReal*(1-(1-(b:ℝ)/(2:ℝ)^w)^T) := by
    let u : (ZMod n)ˣ := if m i then y else 1
    have hmem : image e u (z.val i)∈interval b hb := by
      have h:=z.2 i
      cases hi : m i <;> simpa [hi,u,image,exposed] using h
    have eq:=RSARevealAcceptedMass.slots w e b T hn hw hb u (u.mulRight.bijective.comp perm) (z.val i) hmem
    change (b:ℝ)*nativeWeight w e b T u (z.val i)=_ ∧ _ at eq
    have nz : (b:ℝ)≠0 := by exact_mod_cast pos.ne'
    apply mul_left_cancel₀ nz
    change (b:ℝ)*(nativeWeight w e b T u (z.val i)*_)=_
    rw [←mul_assoc,eq.1,mul_comm,←eq.2]
    ring
  have prod:=Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _=>per i)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at prod
  calc _ = ((∏ i,nativeWeight w e b T (if m i then y else 1) (z.val i))*(1-(1-(b:ℝ)/n)^T)^Fintype.card I)*score e A t (y:ZMod n) m z.val := by ring
       _ = _ := by rw [prod];ring
end Foundations.RSARevealStrategyRates
