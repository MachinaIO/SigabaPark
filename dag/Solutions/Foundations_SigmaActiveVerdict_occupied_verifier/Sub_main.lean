import Definitions.Def_Foundations_SigmaActiveVerdict

open Classical
open Foundations
open SigabaNeo Cslib Turing SchnorrID SigmaNativeFinalResume SigmaActiveFiveGame
open SigmaActiveFrozen (next)
open Foundations.SigmaActiveVerdict

/-- The challenge is sampled on the first open. A malformed finish preserves the pending verifier. A canonical finish consumes it and returns its native verdict. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) {h : ℕ} (keep : Word → Word)
    (check : Check h) (G : Word → Word → Word → Prop) (laws : IDDirectBridge.Laws p I h vk keep G)
    (law : ∀ t c z,check t c z=true ↔ G t (List.ofFn c) z)
    (q : Q) (t : Word) (c : Chal h) (r : Option Word) :
    let s : Session (Chal h) := ⟨some (t,c),r⟩
    let a := next List.ofFn check c q s
    active p I vk sk q (state keep check s)=PMF.pure (a.1,state keep check a.2) := by
  exact Foundations.SigmaActiveVerdict.occupied p I vk sk keep check G laws law q t c r
