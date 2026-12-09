import Definitions.Def_Foundations_EncryptThenSignTight

/-! # Encrypt-then-sign confidentiality after averaging setup

Both challenge worlds draw the same distribution of generated keys and
retained attacker state. The PKE advantage is the difference of their
mixed acceptance probabilities. A single signature forger pays for both. -/
namespace Foundations.EncryptThenSignSetup
open Cslib EncryptThenSignIntegrity
open EncryptThenSignStop (Answer)
open Cslib.Probability.PMF
open EncryptThenSignFair (monitor)
variable {State : Type}

noncomputable def realGame (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :=
  (ProbOracleComp.runWith (EncryptThenSignDifference.step K b false) A []).map Prod.fst

noncomputable def ccaGame (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :=
  (ProbOracleComp.runWith (EncryptThenSignCCA.host K b)
    (ProbOracleComp.simulate (EncryptThenSignCCA.handler K) (monitor K A [])) []).map Prod.fst

noncomputable def sigGame (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) :=
  (ProbOracleComp.runWith (signing K) (EncryptThenSignPublicStop.attack K b A []) []).map fun z => sigWins K z.2 z.1

noncomputable def single (K : Keys) (A : ProbOracleComp Answer Bool) :=
  (ProbOracleComp.runWith (signing K) (EncryptThenSignTight.forger K A) []).map fun z => sigWins K z.2 z.1

noncomputable def mass {α : Type} (μ : PMF α) (f : α → PMF Bool) := ((μ.bind f) true).toReal

theorem average {α : Type} (μ : PMF α) (f g h : α → PMF Bool)
    (hh : ∀ a, |(f a true).toReal - (g a true).toReal| ≤ (h a true).toReal / 2) :
    |mass μ f - mass μ g| ≤ mass μ h / 2 := by
  let w (k : α → PMF Bool) (a : α) := (μ a).toReal * (k a true).toReal
  have sm (k : α → PMF Bool) : Summable (w k) := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _ (summable_toReal μ)
    intro a
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by
      exact (ENNReal.toReal_mono (by simp) ((k a).coe_le_one true)).trans_eq (by simp))
  have eq (k : α → PMF Bool) : mass μ k = ∑' a,w k a := bind_apply_toReal_tsum ..
  simp only [eq,abs_le]
  have dir (x y : α → PMF Bool) (le : ∀ a, (x a true).toReal ≤ (y a true).toReal + (h a true).toReal / 2) :
      (∑' a,w x a) ≤ (∑' a,w y a) + (∑' a,w h a)/2 := by
    rw [← tsum_div_const,← (sm y).tsum_add ((sm h).div_const 2)]
    apply (sm x).tsum_le_tsum _ ((sm y).add ((sm h).div_const 2))
    intro a
    simpa [w,mul_add,div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left (le a) (ENNReal.toReal_nonneg (a:=μ a))
  constructor
  · linarith [dir g f (fun a => by linarith [(abs_le.mp (hh a)).1])]
  · linarith [dir f g (fun a => by linarith [(abs_le.mp (hh a)).2])]

theorem advantage (setup : PMF (Keys × State)) (A : State → ProbOracleComp Answer Bool) :
    let real := fun b => mass setup (fun z => realGame z.1 b (A z.2))
    let cca := fun b => mass setup (fun z => ccaGame z.1 b (A z.2))
    |real false-real true| ≤ |cca false-cca true| + mass setup (fun z => single z.1 (A z.2)) := by
  intro real cca
  let sig := fun b => mass setup (fun z => sigGame z.1 b (A z.2))
  have hf (b : Bool) : |real b-cca b| ≤ sig b / 2 :=
    average setup _ _ _ (fun z => EncryptThenSignTight.fixed z.1 b (A z.2))
  have mixed : (setup.bind (fun z => single z.1 (A z.2))) =
      (uniformOfFintype Bool).bind (fun b => setup.bind fun z => sigGame z.1 b (A z.2)) := by
    simp only [single,EncryptThenSignTight.forger,ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.map_bind,sigGame]
    exact PMF.bind_comm ..
  have hs : mass setup (fun z => single z.1 (A z.2)) = (sig true + sig false)/2 := by
    unfold mass
    rw [mixed,bind_apply_toReal,Fintype.sum_bool]
    simp [sig,mass,uniformOfFintype_apply,Fintype.card_bool]; ring
  have h₁ := abs_sub_le (real false) (cca false) (real true)
  have h₂ := abs_sub_le (cca false) (cca true) (real true)
  rw [abs_sub_comm (cca true) (real true)] at h₂
  linarith [hf false,hf true]
end Foundations.EncryptThenSignSetup
