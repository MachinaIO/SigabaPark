import Definitions.Def_Foundations_ThresholdAccessFamilyTape

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.PrimeShamirTape Foundations.PrimeShamirTapeSchemes Cslib.Crypto.Protocols.SecretSharing Foundations.ThresholdAccessSharing Foundations.ThresholdAccessFamilyTape

theorem solution  :
    ∃ K : ℕ, ∀ {q N k m w : ℕ} [Fact q.Prime] {A : Family N},
      2*q≤2^w → ∀ (b : ℕ) (hs : ∀ S : A, S.val.Nonempty) (e : Fin k ≃ A × Fin N)
        (v : Fin m ≃ Slot A), (sharing w b (forms (q := q) hs e v)).cost ≤ K*(w+work w (w+b*k) m (b*k)+10)^3 ∧
      (∀ a : ZMod q, (sharing w b (forms (q := q) hs e v)).run (toBits w a.val) =
        (LinearSigma.draws q b k).map (fun r => pack w (fun j => share hs a (coins e r) (v j).1 (v j).2))) ∧
      (∀ (S : A) {l : ℕ} (f : Fin l ≃ S.val),
        (recovery w (fun _ : Fin l => (1:ZMod q))).cost ≤ K*(w*l+work w (w*l) 1 0+10)^3 ∧
        ∀ (a : ZMod q) (r : Coins q A), (recovery w (fun _ : Fin l => (1:ZMod q))).run
          (pack w (fun j => share hs a r (f j) ⟨S,(f j).property⟩))=PMF.pure (toBits w a.val)) ∧
      ∀ L, (∀ S : A, ¬ S.val ⊆ L) → ∀ a z : ZMod q, SigmaProtocol.StatClose
        (PrimeShamirTapePrivacy.view w b (forms hs e v) (visible v L) a)
        (PrimeShamirTapePrivacy.view w b (forms hs e v) (visible v L) z) ((k:ENNReal)*((q:ENNReal)/2^b)) := by
  refine ⟨1000000000000000000,?_⟩
  intro q N k m w inst A hw b hs e v
  exact ⟨sharing_cost ..,dealer_law hw b hs e v,fun S _ f => ⟨recovery_cost ..,recover_set hw hs S f⟩,
    fun L hu => Foundations.ThresholdAccessFamilyTape.private_view hw b hs e v L hu⟩
