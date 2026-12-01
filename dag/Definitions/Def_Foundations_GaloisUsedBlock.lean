import Definitions.Def_Foundations_GaloisUsedVerification

/-! Real-cipher integrity for a forgery on a previously encrypted IV,
against adaptive mixed-IV encryption issuing only transmitted tag prefixes. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisUsedBlock
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries GaloisPolynomial GaloisConcreteField
open GaloisVariableTranscript GaloisLaneRisk GaloisShortLane GaloisVerifierKey GaloisUsedVerification
open GaloisLaneCoupling GaloisLaneSecurity
open GaloisPRFObserver (Program run observed)
open GaloisLengths
noncomputable def accept (t u : ℕ) (hw : t+u=128) (M : ℕ) (g : Bits → Bits) (l : History t) (z : Try t) : Prop :=
  ∃ old a,l.lookup z.1=some (old,a) ∧ old≠z.2.1 ∧ max (blocks old) (blocks z.2.1)≤M ∧ actualTag t u hw g z.1 z.2.1=z.2.2
noncomputable def result (t u : ℕ) (hw : t+u=128) (M : ℕ) (h : R) (send : History t → Try t) (l : History t) : Bool := by
  classical exact decide (trial t u hw M h l (send l))
noncomputable def observer {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t) (Q M : ℕ) : Program Bool := do
  let h ← ProbOracleComp.query zeroBits
  program u hw ask (fun l => pure (result t u hw M (bits.symm h) send l)) Q []

theorem plays {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t) (Q M : ℕ) (g : Bits → Bits) :
    let a := observer u hw ask send Q M
    a.IsQueryBounded (1+Q*(L+2)) ∧ run g a=
      (full ask (actual t u hw g) Q []).map (result t u hw M (bits.symm (g zeroBits)) send) := by
  intro a
  constructor
  · exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (fun h =>
      (GaloisVariableTranscript.faithful u hw ask (fun l => pure (result t u hw M (bits.symm h) send l)) g Q []).1)
  · simp only [a,observer,run,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,
      OracleComp.sumHandler,monad_bind_eq_bind,PMF.pure_bind]
    exact ((GaloisVariableTranscript.faithful ..).2).trans (GaloisHashedPrivacy.effects ..)

noncomputable def experiment {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t) (Q M : ℕ) (D : PMF (Bits → Bits)) :=
  prob (D.bind (fun g => (full ask (actual t u hw g) Q []).map (fun l => by
    classical exact decide (accept t u hw M g l (send l))))) (·=true)

theorem faithful_check {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t) (Q M : ℕ) (D : PMF (Bits → Bits)) :
    experiment u hw ask send Q M D=observed D (observer u hw ask send Q M) := by
  unfold experiment observed
  simp only [(plays u hw ask send Q M _).2]
  congr 1
  apply congrArg (PMF.bind D)
  funext g
  apply Probability.PMF.map_congr_on_support
  intro l hl
  have ok := records u hw ask g Q [] (by intro r h;simpa using h) l hl
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,result,accept,validation t u hw M g l (send l) ok]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem integrity {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t)
    (Q B M s k : ℕ) (I : Impl BlockCipher.sig)
    (admit : ∀ l∈(full ask (ideal t u hw) Q []).support,
      (names l).Nodup ∧ (∀ v∈names l,ValidMixed B v) ∧ l.length≤Q) :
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
end Foundations.GaloisUsedBlock
