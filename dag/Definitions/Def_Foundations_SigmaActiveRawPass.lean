import Definitions.Def_Foundations_SigmaActiveObservation
/-! # Raw transcript of a resumed native impersonation attempt
The two continuations retain the first request verbatim, including an arbitrary
commitment encoding. A successful pass contains a response accepted by the
actual Sigma verifier on that raw commitment and challenge. -/
namespace Foundations.SigmaActiveRawPass
open SigabaNeo Cslib SchnorrID SigmaProtocol SigmaNativeFinalResume SigmaActiveVerdict
abbrev W := List Bool
structure Pass where
  t : W
  z : W
  ok : Bool
noncomputable def read (A : Machine 5) {h : ℕ} (f : Check h) (s : Option (Saved A)) (c : Chal h) : Pass :=
  match s with
  | none => ⟨[],[],false⟩
  | some s =>
    let v := play A s List.ofFn f c
    ⟨v.2.head?.getD [],v.1.2.response.getD [],scored f v.1.2⟩
theorem common (A : Machine 5) {h : ℕ} (f : Check h) (s : Option (Saved A)) (c d : Chal h) :
    (read A f s c).t=(read A f s d).t := by
  cases s with
  | none => rfl
  | some s => exact congrArg (·.getD []) (first A s List.ofFn f c d)

theorem verified (R : Relation) (p : Params) (J : Impl sig) (y : R.Y)
    (A : Machine 5) (f : Check p.chalLen)
    (law : ∀ t c z,f t c z=true → Accepting p J y t (List.ofFn c) z)
    (s : Option (Saved A)) (c : Chal p.chalLen) (win : (read A f s c).ok=true) :
    Accepting p J y (read A f s c).t (List.ofFn c) (read A f s c).z := by
  cases s with
  | none => contradiction
  | some s =>
    let v := play A s List.ofFn f c
    have ho : SigmaActiveObservation.invariant c v.1.2 := by
      dsimp only [v];rw [(SigmaActiveFrozen.replay A s List.ofFn f c).1]
      exact SigmaActiveObservation.kept _ _ _ _ _ (by simp [SigmaActiveObservation.invariant])
    have hist : v.2.head?=v.1.2.opened.map Prod.fst := (SigmaActiveFrozen.replay A s List.ofFn f c).2
    change scored f v.1.2=true at win
    change Accepting p J y (v.2.head?.getD []) (List.ofFn c) (v.1.2.response.getD [])
    cases op : v.1.2.opened with
    | none => simp [scored,op] at win
    | some a =>
      obtain ⟨t,e⟩ := a
      have ec : e=c := ho (t,e) (by simp [op])
      subst e
      cases resp : v.1.2.response with
      | none => simp [scored,op,resp] at win
      | some z =>
        simp only [scored,op,resp,Option.any_some] at win
        simpa only [hist,op,resp,Option.map_some,Option.getD_some] using law t c z win

theorem game (d : ID.Params) (I : Impl ID.sig) (vk sk : W) {h : ℕ} (A : Machine 5)
    (keep : W → W) (check : Check h) (G : W → W → W → Prop) (laws : IDDirectBridge.Laws d I h vk keep G)
    (law : ∀ t c z,check t c z=true ↔ G t (List.ofFn c) z) :
    SigmaOrPublicForkEvent.activeWin d I vk sk A =
      (SigmaNativeProbeCapture.sampled A (IDClosedRewind.input d vk) (SigmaActiveRetirement.direct d I sk)).bind
        (fun s => (Probability.PMF.uniformOfFintype (Chal h)).map (fun c => (read A check s c).ok)) := by
  rw [SigmaActivePhase.game]
  apply congrArg (PMF.bind _);funext s
  cases s with
  | none => exact (PMF.map_const ..).symm
  | some s => exact SigmaActiveRealPlay.terminal A s d I vk sk keep check G laws law
end Foundations.SigmaActiveRawPass
