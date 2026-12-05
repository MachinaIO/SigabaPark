import Definitions.Def_Foundations_SigmaProverFork

/-! # Concrete special-soundness reduction for two-stage provers
The loss uses the fair bits actually drawn by the continuation and requires
no coin-distribution or shared-commitment assumptions about the attacker. -/
namespace Foundations.SigmaProverFork
open SigabaNeo Cslib SigmaORView SigmaMachineRewind
open scoped ENNReal
abbrev C (h : ℕ) := Fin h → Bool
theorem security (p u v h r : ℕ) (A M F : Machine) (x : W) (μ : PMF (W × W))
    (first : A.run x=μ.map report) (state : ∀ i∈μ.support,i.1.length=u ∧ i.2.length=v)
    (resp : ∀ i∈μ.support,∀ c : W,c.length=h → ∀ z∈(M.run (encodeTuple [i.1,i.2,c])).support,z.length=r)
    (ok win : W → Bool)
    (ext : ∀ i∈μ.support,∀ c d : C h,c≠d → ∀ z∈(M.run (encodeTuple [i.1,i.2,List.ofFn c])).support,
      ∀ t∈(M.run (encodeTuple [i.1,i.2,List.ofFn d])).support,
      let l := transcript p i.1 (List.ofFn c) z
      let r := transcript p i.1 (List.ofFn d) t
      ok l=true → ok r=true → ((F.run (encodeTuple [l,r])).map win) true=1) :
    let ε := (single p h μ M ok true).toReal
    ε^2-ε/2^h ≤ (((inverter p u v h r A M F).run x).map win true).toReal := by
  let U := Probability.PMF.uniformOfFintype (C h)
  let ans := fun (i : W × W) (c : C h) => M.run (encodeTuple [i.1,i.2,List.ofFn c])
  let test := fun (i : W × W) (c : C h) z => ok (transcript p i.1 (List.ofFn c) z)
  have once := Probability.Rewinding.sq_sub_le_twice μ ans test
  have eq : Probability.Rewinding.once μ (fun _ => U) ans test=single p h μ M ok := by
    simp only [single,answers,uniformWord,BitString.uniformList,Function.comp_def,PMF.map_bind,PMF.map_comp,PMF.bind_map];rfl
  rw [show (Fintype.card (C h):ℝ)=2^h by simp [C],eq] at once
  apply once.trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  rw [run_inverter _ _ _ _ _ _ _ _ _ _ first state resp,PMF.map_bind]
  apply mono_bind
  intro i hi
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
end Foundations.SigmaProverFork
