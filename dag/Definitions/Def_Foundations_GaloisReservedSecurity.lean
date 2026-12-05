import Definitions.Def_Foundations_GaloisReservedRisk
import Definitions.Def_Foundations_GaloisMixedIntegrity

/-! Real block-cipher GCM security with truncated tags and every nonempty IV,
including the twelve-byte zero IV. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisReservedSecurity
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries GaloisPolynomial GaloisConcreteField
open GaloisVariableTranscript GaloisLaneRisk GaloisShortLane GaloisUsedVerification
open GaloisLaneCoupling GaloisLaneSecurity
open GaloisPRFObserver (Program run observed)
open GaloisLengths
open GaloisUsedBlock (experiment observer plays result faithful_check)
open GaloisReservedFlags (sampled deferred Data)
theorem table {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t) (Q B M : ℕ)
    (admit : ∀ l∈(full ask (ideal t u hw) Q []).support,
      (names l).Nodup ∧ (∀ v∈names l,GaloisReservedRisk.Valid B v) ∧ l.length≤Q) :
    prob (sampled u hw ask Q) (fun z => trial t u hw M z.1 z.2.1 (send z.2.1)) ≤
      ((Q+1).choose 2:ℝ)*rate B+((M+1:ℕ):ℝ)/2^t := by
  have gap := GaloisReservedRisk.compare u hw ask Q B admit (fun h l => trial t u hw M h l (send l))
  have idealBound : prob (deferred u hw ask Q) (fun z => trial t u hw M z.1 z.2.1 (send z.2.1)) ≤ ((M+1:ℕ):ℝ)/2^t := by
    unfold deferred
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
    intro l
    change prob ((uniformOfFintype R).map (fun h => (h,GaloisReservedFlags.mark h l))) _ ≤ _
    unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    exact point t u hw M l (send l)
  linarith [le_abs_self (prob (sampled u hw ask Q) (fun z => trial t u hw M z.1 z.2.1 (send z.2.1))-
    prob (deferred u hw ask Q) (fun z => trial t u hw M z.1 z.2.1 (send z.2.1)))]

theorem used {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t)
    (Q B M s k : ℕ) (I : Impl BlockCipher.sig)
    (admit : ∀ l∈(full ask (ideal t u hw) Q []).support,
      (names l).Nodup ∧ (∀ v∈names l,GaloisReservedRisk.Valid B v) ∧ l.length≤Q) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := observer u hw ask send Q M
    let N := 1+Q*(L+2)
    a.IsQueryBounded N ∧ experiment u hw ask send Q M D ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+(N.choose 2:ℝ)/2^128+
      ((Q+1).choose 2:ℝ)*rate B+((M+1:ℕ):ℝ)/2^t := by
  intro D a N
  have quota := (plays u hw ask send Q M id).1
  refine ⟨quota,?_⟩
  let U := uniformOfFintype (Bits → Bits)
  let test := fun z : Data t => result t u hw M z.1 send z.2.1
  have push : (sampled u hw ask Q).map test=U.bind (fun g => run g a) := by
    simp only [sampled,PMF.map_bind,PMF.map_comp,a,(plays u hw ask send Q M _).2]
    rfl
  have eq := congrArg (fun μ : PMF Bool => prob μ (·=true)) push
  change prob ((sampled u hw ask Q).map test) _=observed U a at eq
  unfold prob at eq
  rw [PMF.toOuterMeasure_map_apply] at eq
  have upper := table u hw ask send Q B M admit
  have random : observed U a ≤ ((Q+1).choose 2:ℝ)*rate B+((M+1:ℕ):ℝ)/2^t := by
    rw [← eq]
    have pre : test ⁻¹' {b : Bool | b=true}={z | trial t u hw M z.1 z.2.1 (send z.2.1)} := by ext z;simp [test,result]
    rw [pre]
    exact upper
  have switch := GaloisBlockIntegrity.switching a N quota
  rw [faithful_check]
  change observed D a≤_
  linarith [le_abs_self (observed D a-observed GaloisBlockIntegrity.permutations a),
    le_abs_self (observed GaloisBlockIntegrity.permutations a-observed U a)]
open GaloisHashedIV GaloisTerminalProbe
open GaloisMixedIntegrity (joint wins reduction)
theorem integrity {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t)
    (fill : History t → NonceBytes) (Q B M s k : ℕ) (I : Impl BlockCipher.sig) (pos : 1≤M)
    (admit : ∀ l∈(full (augment Q ask send fill) (ideal t u hw) (Q+1) []).support,
      (names l).Nodup ∧ (∀ v∈names l,GaloisReservedRisk.Valid B v) ∧ l.length≤Q+1) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := GaloisUsedBlock.observer u hw (augment Q ask send fill) (fun l => send l.tail) (Q+1) M
    let N := 1+(Q+1)*(L+2)
    a.IsQueryBounded N ∧ prob (joint u hw ask Q D) (wins u hw M send) ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+(N.choose 2:ℝ)/2^128+
      ((Q+2).choose 2:ℝ)*rate B+((M+1:ℕ):ℝ)/2^t := by
  intro D a N
  obtain ⟨quota,bound⟩ := used u hw (augment Q ask send fill) (fun l => send l.tail) (Q+1) B M s k I admit
  exact ⟨quota,(reduction u hw ask send fill Q M pos D).trans bound⟩

theorem privacy {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (test : History t → Bool)
    (q B s k : ℕ) (I : Impl BlockCipher.sig)
    (valid : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,GaloisReservedRisk.Valid B v) ∧ l.length≤q) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := program u hw ask (fun l => pure (test l)) q []
    let N := q*(L+2)
    a.IsQueryBounded N ∧
      |success u hw ask (fun l => pure (test l)) q D-
        prob (full ask (ideal t u hw) q []) (fun z => test z=true)| ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+
        (N.choose 2:ℝ)/2^128+((q+1).choose 2:ℝ)*rate B := by
  intro D a N
  obtain ⟨quota,gap⟩ := GaloisVariableTranscript.switch u hw ask (fun l => pure (test l)) q s k I
  refine ⟨quota,(abs_sub_le _ _ _).trans (add_le_add gap ?_)⟩
  let view := fun z : Data t => test z.2.1
  have realLaw : (sampled u hw ask q).map view =
      (uniformOfFintype (Bits → Bits)).bind (fun g => transcript u hw ask (fun l => pure (test l)) g q []) := by
    simp only [sampled,PMF.map_bind,PMF.map_comp,GaloisHashedPrivacy.effects]
    rfl
  have idealLaw : (deferred u hw ask q).map view=(full ask (ideal t u hw) q []).map test := by
    simp only [deferred,PMF.map_bind,PMF.map_comp]
    change (uniformOfFintype R).bind (fun _ => (full ask (ideal t u hw) q []).map test) = _
    simp
  have eq := congrArg (fun μ : PMF Bool => μ.toOuterMeasure {b | b=true}) realLaw
  have ei := congrArg (fun μ : PMF Bool => μ.toOuterMeasure {b | b=true}) idealLaw
  rw [PMF.toOuterMeasure_map_apply] at eq
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply] at ei
  have b := GaloisReservedRisk.compare u hw ask q B valid (fun _ l => test l=true)
  unfold prob at b ⊢
  unfold success
  unfold prob
  change (deferred u hw ask q).toOuterMeasure _ = (full ask (ideal t u hw) q []).toOuterMeasure {l | test l=true} at ei
  rw [←eq,←ei]
  exact b
end Foundations.GaloisReservedSecurity
