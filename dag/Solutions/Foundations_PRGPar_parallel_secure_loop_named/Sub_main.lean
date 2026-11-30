import Definitions.Def_Foundations_Impl_PRGParallel_LoopMachines

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (n t secBits' : ℕ)
    (hn : n ≤ 2 ^ t) (g : Impl PRG.sig) (f : List Bool → List Bool)
    (hf : PRGPar.Computes p g f) (hw : PRG.WellFormed p g) :
    PRGPar.IsParallel p n secBits' f (PRGPar.parLoopImpl p n secBits' g) ∧
      PRG.cost (PRGPar.parLoopImpl p n secBits' g) ≤
        PRGPar.parLoopC p n secBits' * PRG.cost g ^ 6 ∧
      PRG.WellFormed (PRGPar.parParams p n secBits') (PRGPar.parLoopImpl p n secBits' g) ∧
      (PRG.Secure p g →
        (2 : ℝ) ^ secBits' * (2 ^ (2 * t) *
          ((PRGPar.redLoopF p n secBits' t * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
        PRG.Secure (PRGPar.parParams p n secBits') (PRGPar.parLoopImpl p n secBits' g)) := by
  have hfl := PRGPar.length_of_wellFormed hf hw
  have hP := PRGPar.isParallel_parLoopImpl p n secBits' g f hf hfl
  refine ⟨hP, PRGPar.cost_parLoopImpl_le p n secBits' g,
    PRGPar.wellFormed_par p n secBits' f hfl _ hP, fun hsec hpar => ?_⟩
  exact PRGPar.secure_of_reductionLaw p n secBits' t (PRGPar.redLoopF p n secBits' t * PRG.cost g ^ 6)
    hn g f hf hfl hsec _ hP (fun A => ⟨PRGPar.machBL p n secBits' t (g.machine PRG.Alg.gen) A,
      PRGPar.reductionLaw_machBL p n secBits' t g f hf hfl A,
      PRGPar.cost_machBL_le p n secBits' t (g.machine PRG.Alg.gen) A⟩) hpar
