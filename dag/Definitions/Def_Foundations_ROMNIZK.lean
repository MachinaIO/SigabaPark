import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_NIZK

/-! # Noninteractive proof correctness and soundness in the ROM
Boneh–Shoup Chapter 20, Definitions 20.3–4 in the ideal model of §8.10. As in NIProof,
the propositions are completeness and soundness. The verifier continues from the prover's
or adversary's hash state. A verifier querying a previously unseen point can be randomized by
the experiment even though its tape program ignores private coins. -/
namespace Foundations.ROMNIProof
open SigabaNeo ROM
abbrev Implementation := ROM.Impl NIProof.sig
variable (h : ROM.Params) (R : SigmaProtocol.Relation) (p : NIProof.Params) (i : Implementation)

noncomputable def prove (x : R.X) (y : R.Y) :=
  i.out1 h NIProof.Alg.prove (NIProof.paramsWord R p) [R.encX x,R.encY y]
noncomputable def verify (statement proof : Word) :=
  i.out1 h NIProof.Alg.verify (NIProof.paramsWord R p) [statement,proof]
def Correct := ∀ x y, R.rel x y → ∀ t ∈ (prove h R p i x y empty).support,
  ∀ v ∈ (verify h R p i (R.encY y) t.1 t.2).support, v.1 = [true]

noncomputable def experiment (A : Machine 1) : PMF (Option Word × Word) :=
  (A.runWith (fun q => ROM.hash h true q.2) (NIProof.paramsWord R p) empty).bind fun r =>
    match decodeArgs 2 r.1 with
    | some [y,π] => (verify h R p i y π r.2).map fun t => (some y,t.1)
    | _ => PMF.pure (none,[])

def Sound := ∀ A : Machine 1, WinBits p.secBits A.cost (prob (experiment h R p i A) fun r =>
  r.2 = [true] ∧ ∃ y : R.Y, r.1 = some (R.encY y) ∧ ¬ R.InL y)
def cost := i.cost [NIProof.Alg.prove,NIProof.Alg.verify]
end Foundations.ROMNIProof
