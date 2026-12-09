import Definitions.Def_Foundations_ThresholdSpanTape

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.PrimeShamirTape Foundations.PrimeShamirTapeSchemes Cslib.Crypto.Protocols.SecretSharing Foundations.ThresholdSpanTape

theorem solution  :
    ∃ K : ℕ, ∀ {q N k w : ℕ} [Fact q.Prime], 2*q≤2^w → ∀ (b : ℕ) (M : Fin N → Linear q k),
      (sharing w b (coefficients ∘ M)).cost ≤ K*(w+work w (w+b*k) N (b*k)+10)^3 ∧
      (∀ a, (sharing w b (coefficients ∘ M)).run (toBits w a.val) =
        (LinearSigma.draws q b k).map (fun r => pack w (fun i => M i (a,r)))) ∧
      (∀ (J : Finset (Fin N)), ThresholdSpanSharing.accepts M J → ∀ {m : ℕ} (e : Fin m ≃ J),
        ∃ c : Fin m → ZMod q, (recovery w c).cost ≤ K*(w*m+work w (w*m) 1 0+10)^3 ∧
        ∀ a r, (recovery w c).run (pack w (fun i => M (e i) (a,r)))=PMF.pure (toBits w a.val)) ∧
      ∀ J, ¬ThresholdSpanSharing.accepts M J → ∀ a z, SigmaProtocol.StatClose
        (PrimeShamirTapePrivacy.view w b (coefficients ∘ M) J a) (PrimeShamirTapePrivacy.view w b (coefficients ∘ M) J z)
        ((k:ENNReal)*((q:ENNReal)/2^b)) := by
  refine ⟨1000000000000000000,?_⟩
  intro q N k w inst hw b M
  refine ⟨sharing_cost ..,?_,?_,fun J hj => private_view hw b M J hj⟩
  · intro a; simpa only [Function.comp_apply,coefficients_eval] using sharing_law hw b (coefficients ∘ M) a
  · intro J hj m e
    obtain ⟨c,h⟩ := recover_qualified hw M J hj e
    exact ⟨c,recovery_cost ..,h⟩
