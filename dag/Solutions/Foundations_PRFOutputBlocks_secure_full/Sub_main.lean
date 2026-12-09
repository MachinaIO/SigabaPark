import Definitions.Def_Foundations_PRFOutputBlocksReduction

open Foundations SigabaNeo Foundations.PRFOutputBlocks

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) (hf : PRF.WellFormed p I) :
    let g := Generator.impl s p I t e
    PRG.WellFormed (params s p t) g ∧ PRG.cost g ≤ Generator.costBound s p I t ∧
    (∀ A : Machine, let B := Reduction.red s p t e A
      B.cost ≤ Reduction.factor s p t e * A.cost ∧
      outputsOne (PRF.prfExp p (PRF.realFun p I) B) = A.acceptProb (PRG.realInstance (params s p t) g) ∧
      outputsOne (PRF.prfExp p (PRF.idealFun p) B) = A.acceptProb (PRG.idealInstance (params s p t))) ∧
    (PRF.Secure p I → 2^s*Reduction.factor s p t e ≤ 2^p.secBits → PRG.Secure (params s p t) g) := by
  refine ⟨Generator.wellFormed _ _ _ _ _ hf,Generator.machine_cost ..,?_,Reduction.secure s p I t e hf⟩
  intro A
  refine ⟨Reduction.red_cost ..,?_⟩
  obtain ⟨hr,hi⟩ := exact_views s p I t e A
  rw [← Generator.real_instance] at hr
  constructor
  · rw [Reduction.experiment _ _ _ _ _ _ (by
        intro g hg x hx y hy
        obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
        exact (hf k x (Cslib.BitString.length_of_mem_support_uniformList hk) hx y hy).le),
      hr,PRPSwitch.outputsOne_map]
    rfl
  · rw [Reduction.experiment _ _ _ _ _ _ (by
        intro g hg x _ y hy
        obtain ⟨f,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
        rw [(PMF.mem_support_pure_iff ..).mp hy];exact (PRF.funWord_length _).le),
      hi,PRPSwitch.outputsOne_map]
    rfl
