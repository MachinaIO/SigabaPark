import Definitions.Def_Foundations_LinearSigma_Uniform
import Definitions.Def_Foundations_LinearSigma_Matrix

open SigabaNeo Foundations Foundations.LinearSigma Foundations.LinearSigma.Generic

theorem solution : ∃ C d : ℕ, ∀ (q m n t : ℕ) [Fact q.Prime] (G : Type)
    [AddCommGroup G] [Module (ZMod q) G] (ex : Vec q n ↪ Word) (ev : (Fin m → G) ↪ Word)
    (ey : Statement G m n ↪ Word) (desc : Word),
    let M := matrixModel ex ev ey desc
    ∀ (p : SigmaProtocol.Params) (K : Arithmetic M t p) (R : Registry),
    2^p.chalLen ≤ q → n*q*2^p.secBits ≤ 2^t →
    ∃ u : Submission (SigmaProtocolStat M.rel p) R,
      (∀ i, u.deps i = []) ∧ u.impl = implementation K ∧
      u.N ≤ C*(inputSize K+1)^d ∧ Spec (SigmaProtocolStat M.rel p) R u := by
  obtain ⟨C,d,hcost⟩ := size_polynomial
  refine ⟨C,d,?_⟩
  intro q m n t _ G _ _ ex ev ey desc
  dsimp only
  intro p K R hq he
  let M := matrixModel ex ev ey desc
  let I := implementation K
  let u : Submission (SigmaProtocolStat M.rel p) R :=
    { impl := I, deps := fun _ => [], N := SigmaProtocol.cost I }
  refine ⟨u,fun _ => rfl,rfl,(cost_bound K).trans (hcost _),fun (i : Fin 3) _ => ?_,le_rfl⟩
  show if i = 0 then SigmaProtocol.Correct M.rel p I
    else if i = 1 then SigmaProtocol.SpecialSound M.rel p I
    else SigmaProtocol.SpecialSHVZK M.rel p I
  split_ifs
  · exact LinearSigma.correct (laws K)
  · exact LinearSigma.sound (laws K) hq
  · exact statistical K he

