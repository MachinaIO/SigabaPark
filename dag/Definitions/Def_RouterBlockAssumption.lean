import Definitions.Def_StreamedRouterBlock
import SigabaNeo.Trusted.Assumption
import CslibFrontier.Probability.BitString

/-! Candidate for the single-block, message-only router in SigabaPark PR 173. -/
namespace RouterBlockCandidate

private noncomputable def uniformWord (n : ℕ) : PMF (List Bool) :=
  Cslib.BitString.uniformList n

/-- A uniform secret key is sampled anew in each instance. Only the output is given out. -/
noncomputable def singleBlockProblem : SigabaNeo.Problem :=
  .decision ((uniformWord 256).bind StreamedRouterBlock.machine.run) (uniformWord 512)

/-- Fixed concrete challenge. The numerical strength is a conjecture subject to review. -/
noncomputable def singleBlock128 : SigabaNeo.Assumption where
  Params := Unit
  problem := fun _ ↦ singleBlockProblem
  H := fun _ ↦ 128

#check (singleBlock128 : SigabaNeo.Assumption)

end RouterBlockCandidate
