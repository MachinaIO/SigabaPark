import Definitions.Def_Foundations_BonehBoyenSampledKey

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SampledKey
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints
open scoped ENNReal

theorem solution (P : CP) (hq : 3<P.val.q) (t : ℕ) (a b i j κ δ : F P) (E : Word → Prop) :
    (1-(1/2:ℝ)^t)*prob ((BLSGroupROM.uniformScalar P).map fun v =>
      output P i j κ δ (v.val:F P) (pt P a) (pt P b)) E ≤
      prob ((stage P t).M.run (encodeTuple (input P i j κ δ (P.val.g1 a.val) (P.val.g1 b.val)))) E :=
  Foundations.BonehBoyen.SampledKey.event P hq t a b i j κ δ E
