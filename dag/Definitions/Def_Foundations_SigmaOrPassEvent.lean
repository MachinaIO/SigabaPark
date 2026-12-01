import Definitions.Def_Foundations_SigmaOrRawGuardedInstall
import Definitions.Def_Foundations_IDDirectTransfer

/-! From the public win bit in the active ID game to two physical passes
with a common accepting commitment and distinct challenges. The event
observer needs no additional extractor-success hypothesis. -/
namespace Foundations.SigmaOrPublicForkEvent
open SigabaNeo Cslib SigmaActiveFiveInstall
abbrev Word := List Bool
def passed (good : Word → Word → Word → Prop) (w : Word) := ∃ t c z d v,
  good t c z ∧ good t d v ∧ c≠d ∧ w=encodeTuple [encodeTuple [c,z],encodeTuple [d,v]]
open Classical in
noncomputable def observe (g : Word → Word → Word → Prop) (w : Word) := PMF.pure (decide (passed g w))
noncomputable def activeWin (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (A : Machine 5) :=
  (A.runWith (SigmaActiveFiveGame.active p I vk sk) (IDClosedRewind.input p vk) {}).map (fun z => z.2.won)
theorem direct (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (ℓ : ℕ) (keep : Word → Word)
    (good : Word → Word → Word → Prop) (verifier : IDDirectBridge.Laws p I ℓ vk keep good) (B : Machine 3) :
    let ε := (IDDirectBridge.win p I vk sk B true).toReal
    ε^2-ε/2^ℓ≤(IDDirectBridge.feed p ℓ B vk (observe good) true).toReal := by
  classical
  have lower := IDDirectBridge.fork_bound p I vk sk ℓ keep good verifier B
  dsimp only at lower ⊢
  apply lower.trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  apply IDDirectBridge.transfer p I vk sk ℓ keep good verifier B
  intro u c z d t h₁ h₂ ne
  have yes : passed good (encodeTuple [encodeTuple [c,z],encodeTuple [d,t]]) := ⟨u,c,z,d,t,h₁,h₂,ne,rfl⟩
  simp [observe,yes]
end Foundations.SigmaOrPublicForkEvent
