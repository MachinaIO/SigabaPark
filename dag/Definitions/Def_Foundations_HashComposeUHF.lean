import Definitions.Def_Foundations_HashComposeSecurity
import Definitions.Def_Foundations_HashOffsetGame

/-! # Computational universal hashing followed by a finite-domain PRF
The hash is evaluated by the supplied Foundations implementation. Each fixed
message-pair collision is bounded with an explicitly budgeted tape printer. -/
namespace Foundations.HashComposeUHF
open Cslib SigabaNeo EncodedPRF HashComposeTrace HashPairBudget
open MeasureTheory
local instance : MeasurableSpace (List Bool) := ⊤

noncomputable def digest (p : UHF.Params) (I : Impl UHF.sig) (k m : List Bool) :
    Relay.WordLe (I.machine UHF.Alg.hash).time :=
  ⟨value p I k m, HashOffsetGame.length_hash I (UHF.paramsWord p) k m _ (by rw [hash_eq p I k m]; simp)⟩

theorem compose {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (p : UHF.Params) (I : Impl UHF.sig) (secure : UHF.ComputationalUHF p I)
    (e : M ↪ List Bool) (valid : ∀ m, UHF.IsMsg p.msgLens (e m)) (a : Tree M Y)
    (F : PMF (Relay.WordLe (I.machine UHF.Alg.hash).time → Y))
    (Q : ℕ) (depth : ∀ f, (record f a).2.length ≤ Q) :
    let μ := uniformWord p.keyLen
    let h := fun k m => digest p I k (e m)
    let win := fun G => prob (μ.bind fun k => PMF.map (fun g => (transcript (g ∘ h k) a).1) G) (·=true)
    let ideal := prob ((Probability.PMF.uniformOfFintype (M → Y)).map fun f => (transcript f a).1) (·=true)
    let U := Probability.PMF.uniformOfFintype (Relay.WordLe (I.machine UHF.Alg.hash).time → Y)
    |win F - ideal| ≤ |win F - win U| + (Q.choose 2 : ℝ)*(budget p/(2:ℝ)^p.secBits) := by
  classical
  apply HashComposeSecurity.bound _ _ _ _ _ _ (by positivity) _ depth
  intro x y hne
  have hp := pair_le p I secure _ _ (valid x) (valid y) (fun he => hne (e.injective he))
  unfold prob
  unfold Measure.real at hp
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)] at hp
  simpa only [digest,Subtype.mk.injEq] using hp

end Foundations.HashComposeUHF
