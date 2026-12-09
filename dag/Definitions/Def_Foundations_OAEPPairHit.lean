import Definitions.Def_Foundations_OAEPCacheSolver
import Definitions.Def_Foundations_OAEPTargetHit
/-! The existing same-cache two-slot extractor runs on the actual TDF
challenge input. Its success is measured by ordinary TDF one-wayness. -/
namespace Foundations.OAEPPairHit
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPCacheAddress
open scoped ENNReal

abbrev represented := OAEPCacheSolver.represented false 2 2
noncomputable def game (p : ROM.Params) (D : Trapdoor) (A : Machine 1) :=
  ((TDF.draw D.t D.impl).map fun t => (TDF.view D.t t,t.x)).bind fun z =>
    (OAEPCacheSolver.snapshot p A z.1).map (z.2,·)
noncomputable def solver (p : ROM.Params) (A : Machine 1) (i j : ℕ) :=
  OAEPCacheSolver.solver false (OAEPSnapshotMachine.machine p A) i j 2 2

theorem cost : ∃ K d : ℕ,∀ (p : ROM.Params) (A : Machine 1) (i j : ℕ),i≤A.time → j≤A.time →
    (solver p A i j).cost≤K*(1+p.maxInput+p.outLen+A.cost)^d := by
  obtain ⟨C,d,b⟩ := OAEPCacheSolver.uniform
  refine ⟨C*5^d,d,?_⟩;intro p A i j hi hj
  have bound : 1+p.maxInput+p.outLen+A.cost+2+2≤5*(1+p.maxInput+p.outLen+A.cost) := by omega
  exact ((b false p A i j 2 2 hi hj).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound d))).trans_eq
    (by rw [mul_pow,Nat.mul_assoc])

theorem extract (p : ROM.Params) (D : Trapdoor) (A : Machine 1) :
    ∃ i≤A.time,∃ j≤A.time,prob (game p D A) (fun z => represented z.1 z.2) ≤
      ((A.time+1:ℕ):ℝ)^2*TDF.owAdv D.t D.impl (solver p A i j) := by
  let μ := (TDF.draw D.t D.impl).map fun t => (TDF.view D.t t,t.x)
  obtain ⟨i,hi,j,hj,hit⟩ := OAEPCacheSolver.extraction false 2 2 p A μ
  refine ⟨i,hi,j,hj,?_⟩
  let B := solver p A i j
  have eqn : (μ.bind fun z => (B.run z.1).map (z.2,·)).toOuterMeasure {z | z.2=z.1} =
      (TDF.powGame id D.t D.impl B).toOuterMeasure {z | z.1=z.2} := by
    simp only [μ,PMF.bind_map,TDF.powGame,PMF.toOuterMeasure_bind_apply,Function.comp_apply,PMF.toOuterMeasure_map_apply]
    rfl
  change (game p D A).toOuterMeasure {z | represented z.1 z.2}≤
    _*(μ.bind fun z => (B.run z.1).map (z.2,·)).toOuterMeasure {z | z.2=z.1} at hit
  rw [eqn] at hit
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (Probability.PMF.toOuterMeasure_ne_top _ _)) hit
  simpa only [prob,TDF.owAdv,TDF.powAdv,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,B] using real

theorem uniform : ∃ K d : ℕ,∀ (p : ROM.Params) (D : Trapdoor) (A : Machine 1),
    ∃ B : Machine,B.cost≤K*(1+p.maxInput+p.outLen+A.cost)^d ∧
      prob (game p D A) (fun z => represented z.1 z.2)≤((A.time+1:ℕ):ℝ)^2*TDF.owAdv D.t D.impl B := by
  obtain ⟨K,d,bound⟩ := cost
  refine ⟨K,d,?_⟩;intro p D A
  obtain ⟨i,hi,j,hj,bd⟩ := extract p D A
  exact ⟨_,bound p A i j hi hj,bd⟩
end Foundations.OAEPPairHit
