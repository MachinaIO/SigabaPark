import Definitions.Def_Foundations_SigmaProverSecurity
import Definitions.Def_Foundations_SigmaSelection

/-! # Concurrent witness-independent probing followed by physical replay
The probing adversary returns its commitment and private state through the
two-channel game. A closed tape machine runs the two responses and extractor
on that saved word. Witness independence transfers this whole output law. -/
namespace Foundations.SigmaActiveMachine
open SigabaNeo Cslib SigmaProverFork SigmaORView SigmaSelection
open SigmaMachineRewind (mono_bind)
open scoped ENNReal
noncomputable def resume (p u v h r : ℕ) (M F : Machine) :=
  (twice p u v h r M).M.andThenLin F

theorem saved (p u v h r : ℕ) (M F : Machine) (D : PMF W) (μ : PMF (W × W))
    (first : D=μ.map report) (state : ∀ i∈μ.support,i.1.length=u ∧ i.2.length=v)
    (resp : ∀ i∈μ.support,∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [i.1,i.2,c])).support,z.length=r)
    (ok win : W → Bool)
    (ext : ∀ i∈μ.support,∀ c d : C h,c≠d → ∀ z∈(M.run (encodeTuple [i.1,i.2,List.ofFn c])).support,
      ∀ t∈(M.run (encodeTuple [i.1,i.2,List.ofFn d])).support,
      let l := transcript p i.1 (List.ofFn c) z
      let r := transcript p i.1 (List.ofFn d) t
      ok l=true → ok r=true → ((F.run (encodeTuple [l,r])).map win) true=1) :
    let ε := (single p h μ M ok true).toReal
    ε^2-ε/2^h ≤ ((D.bind (resume p u v h r M F).run).map win true).toReal := by
  let U := Probability.PMF.uniformOfFintype (C h)
  let ans := fun (i : W × W) (c : C h) => M.run (encodeTuple [i.1,i.2,List.ofFn c])
  let test := fun (i : W × W) (c : C h) z => ok (transcript p i.1 (List.ofFn c) z)
  have once := Probability.Rewinding.sq_sub_le_twice μ ans test
  have eq : Probability.Rewinding.once μ (fun _ => U) ans test=single p h μ M ok := by
    simp only [single,answers,uniformWord,BitString.uniformList,Function.comp_def,PMF.map_bind,PMF.map_comp,PMF.bind_map];rfl
  rw [show (Fintype.card (C h):ℝ)=2^h by simp [C],eq] at once
  apply once.trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  rw [first,PMF.bind_map,PMF.map_bind]
  apply mono_bind
  intro i hi
  change _ ≤ ((((twice p u v h r M).M.andThenLin F).run (encodeTuple [i.1,i.2])).map win) true
  rw [Machine.run_andThenLin,run_twice _ _ _ _ _ _ _ _ (state i hi).1 (state i hi).2 (resp i hi)]
  simp only [SigmaCompose.pair,PMF.bind_bind,PMF.bind_map,PMF.map_bind,Function.comp_apply]
  simp only [answers,uniformWord,BitString.uniformList,Function.comp_def,PMF.bind_bind,PMF.bind_map,PMF.map_bind]
  apply mono_bind
  intro c _
  rw [PMF.bind_comm (M.run _) (Probability.PMF.uniformOfFintype (C h))]
  apply mono_bind
  intro d _
  apply mono_bind
  intro z hz
  apply mono_bind
  intro t ht
  let l := transcript p i.1 (List.ofFn c) z
  let rr := transcript p i.1 (List.ofFn d) t
  change PMF.pure (ok l && ok rr && c != d) true ≤ ((F.run (encodeTuple [l,rr])).map win) true
  by_cases good : ok l=true ∧ ok rr=true ∧ c≠d
  · rw [ext i hi c d good.2.2 z hz t ht good.1 good.2.1];exact PMF.coe_le_one _ _
  · have no : (ok l && ok rr && c != d)=false := by simpa using good
    simp [no]

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
theorem active (R : SigmaProtocol.Relation) (par : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (wi : SigmaProtocol.WitnessIndependent R par J) (B : Machine 2) (y : R.Y)
    (w : I → R.X) (valid : ∀ i,R.rel (w i) y) (i₀ : I)
    (p u v h r : ℕ) (M F : Machine) (μ : PMF (W × W))
    (first : SigmaProtocol.wiOutput R par J B (w i₀) y=μ.map report)
    (state : ∀ i∈μ.support,i.1.length=u ∧ i.2.length=v)
    (resp : ∀ i∈μ.support,∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [i.1,i.2,c])).support,z.length=r)
    (ok : W → Bool) (pick : W → Option I)
    (ext : ∀ i∈μ.support,∀ c d : C h,c≠d → ∀ z∈(M.run (encodeTuple [i.1,i.2,List.ofFn c])).support,
      ∀ t∈(M.run (encodeTuple [i.1,i.2,List.ofFn d])).support,
      let l := transcript p i.1 (List.ofFn c) z
      let r := transcript p i.1 (List.ofFn d) t
      ok l=true → ok r=true → ((F.run (encodeTuple [l,r])).map (fun o => (pick o).isSome)) true=1) :
    let D := fun i => (SigmaProtocol.wiOutput R par J B (w i) y).bind (resume p u v h r M F).run
    let ε := (single p h μ M ok true).toReal
    (ε^2-ε/2^h)*(factor (I:=I) false).toReal ≤ (trial D pick false true).toReal := by
  intro D ε
  have eq (i : I) : D i=D i₀ := congrArg (fun d : PMF W => d.bind (resume p u v h r M F).run)
    (wi B y (w i) (w i₀) (valid i) (valid i₀))
  rw [independent_trial D i₀ eq,ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_right (saved p u v h r M F _ μ first state resp ok _ ext) ENNReal.toReal_nonneg
end Foundations.SigmaActiveMachine
