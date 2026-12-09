import Definitions.Def_Foundations_PrimeShamirTapePrivacy

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.PrimeShamirTape Foundations.PrimeShamirTapeSchemes Cslib.Crypto.Protocols.SecretSharing

theorem Foundations.PrimeShamirTapeSchemes.shamir_implementation_uniform  :
    ∃ K : ℕ, ∀ {q N m w : ℕ} [Fact q.Prime], 2*q≤2^w → ∀ (b : ℕ)
      (p : Shamir.Params (ZMod q) (Fin N)) (idx : Fin m → Fin N), Function.Injective idx → p.threshold<m →
      (sharing w b (shamirRow p)).cost + (recovery w (lagrange p idx)).cost ≤
        K*((w+work w (w+b*p.threshold) N (b*p.threshold)+10)^3 + (w*m+work w (w*m) 1 0+10)^3) ∧
      (∀ a, (sharing w b (shamirRow p)).run (toBits w a.val)=
        (LinearSigma.draws q b p.threshold).map (fun r => pack w (Shamir.share p r a))) ∧
      (∀ r a, (recovery w (lagrange p idx)).run (pack w (fun j => Shamir.share p r a (idx j))) =
        PMF.pure (toBits w a.val)) ∧
      ∀ J, ¬ Shamir.authorized p J → ∀ a z, SigmaProtocol.StatClose
        (PrimeShamirTapePrivacy.view w b (shamirRow p) J a) (PrimeShamirTapePrivacy.view w b (shamirRow p) J z)
        ((p.threshold:ENNReal)*((q:ENNReal)/2^b)) := by
  sorry
