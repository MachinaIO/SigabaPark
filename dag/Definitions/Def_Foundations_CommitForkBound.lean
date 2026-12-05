import Definitions.Def_Foundations_CommitForkMachine
import Definitions.Def_Foundations_CPACipher

/-! Unconditional forcing probability in §3.12. At the common first-stage
transcript, sample the two independent continuation tapes and their verifier
bits. A successful fork is a valid output in the actual binding game. -/
namespace Foundations.CommitFork
open SigabaNeo Cslib Cslib.Probability.PMF
abbrev First := List Bool → PMF (List Bool × List Bool)
noncomputable def trials (p : Commitment.Params) (im : Impl Commitment.sig)
    (μ : First) (U V : Machine) : PMF (Bool × Bool) :=
  (Commitment.setup p im).bind fun pp => (μ pp).bind fun cs =>
    (U.run cs.2).bind fun u => (V.run cs.2).bind fun v =>
      (Commitment.verify p im pp [false] cs.1 u).bind fun a =>
        (Commitment.verify p im pp [true] cs.1 v).map fun b => (a,b)

noncomputable def branch (p : Commitment.Params) (im : Impl Commitment.sig)
    (μ : First) (D : Machine) (b : Bool) :=
  (Commitment.setup p im).bind fun pp => (μ pp).bind fun cs =>
    (D.run cs.2).bind fun o => Commitment.verify p im pp [b] cs.1 o

theorem marginal (p : Commitment.Params) (im : Impl Commitment.sig) (μ : First) (U V : Machine) :
    (trials p im μ U V).map Prod.fst = branch p im μ U false ∧
    (trials p im μ U V).map Prod.snd = branch p im μ V true := by
  constructor <;> simp [trials,branch,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.map_const,PMF.map_id,PMF.map]

theorem binding_law (p : Commitment.Params) (im : Impl Commitment.sig) (μ : First) (F U V : Machine)
    (hm : 1 ∈ p.msgLens)
    (hF : ∀ pp ∈ (Commitment.setup p im).support, F.run (Commitment.advInput p pp) =
      (μ pp).map (fun cs => encodeTuple [cs.1,cs.2])) :
    Commitment.bindExp p im (fork F U V) = (trials p im μ U V).map (fun x => x.1 && x.2) := by
  unfold Commitment.bindExp trials
  simp only [PMF.map_bind]
  apply bind_congr_on_support
  intro pp hp
  rw [fork_law _ _ _ _ _ (hF pp hp)]
  simp only [PMF.bind_bind,PMF.bind_map]
  congr 1
  funext cs
  congr 1
  funext u
  congr 1
  funext v
  have hd := CPACipher.decodeArgs_encodeTuple [cs.1,[false],u,[true],v]
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd] at hd
  have hne : ([false] : List Bool) ≠ [true] := by decide
  simp [Function.comp_def,hd,Commitment.isDoubleOpening,Commitment.IsMsg,HasLen,hm,hne,PMF.map_comp]

theorem mass (μ : PMF (Bool × Bool)) :
    ((μ.map Prod.fst) true).toReal + ((μ.map Prod.snd) true).toReal ≤
      1 + ((μ.map (fun x => x.1 && x.2)) true).toReal := by
  have hsum := sum_toReal μ
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at hsum
  simp [map_apply_toReal,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [ENNReal.toReal_add (μ.apply_ne_top _) (μ.apply_ne_top _),ENNReal.toReal_add (μ.apply_ne_top _) (μ.apply_ne_top _)]
  linarith [ENNReal.toReal_nonneg (a := μ (false,false))]

theorem sender (p : Commitment.Params) (im : Impl Commitment.sig) (μ : First) (F U V : Machine)
    (hm : 1 ∈ p.msgLens) (hb : Commitment.Binding p im)
    (hF : ∀ pp ∈ (Commitment.setup p im).support, F.run (Commitment.advInput p pp) =
      (μ pp).map (fun cs => encodeTuple [cs.1,cs.2])) :
    ((branch p im μ U false true).toReal + (branch p im μ V true true).toReal)/2 ≤
      1/2 + (forkBudget F U V : ℝ)/(2*2^p.secBits) := by
  obtain ⟨e₀,e₁⟩ := marginal p im μ U V
  have h := mass (trials p im μ U V)
  rw [e₀,e₁,← binding_law p im μ F U V hm hF] at h
  have hb' := hb (fork F U V)
  have he : prob (Commitment.bindExp p im (fork F U V)) (fun w => w = true) =
      ((Commitment.bindExp p im (fork F U V)) true).toReal := by
    unfold prob
    rw [← PMF.toOuterMeasure_apply_singleton]
    rfl
  unfold WinBits at hb'
  rw [he] at hb'
  have hc : ((Commitment.bindExp p im (fork F U V)) true).toReal ≤
      (forkBudget F U V : ℝ)/2^p.secBits := by
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact hb'.trans (by exact_mod_cast fork_cost F U V)
  have e : (forkBudget F U V : ℝ)/(2*2^p.secBits) =
      ((forkBudget F U V : ℝ)/2^p.secBits)/2 := by ring
  linarith
end Foundations.CommitFork
