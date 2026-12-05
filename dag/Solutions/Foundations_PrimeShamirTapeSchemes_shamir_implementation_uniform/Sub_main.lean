import Definitions.Def_Foundations_PrimeShamirTapePrivacy

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.PrimeShamirTape Foundations.PrimeShamirTapeSchemes Cslib.Crypto.Protocols.SecretSharing

theorem solution  :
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
  refine ⟨1000000000000000000,?_⟩
  intro q N m w inst hw b p idx hi hm
  refine ⟨?_,?_,shamir_recover hw p idx hi hm,fun J hj => PrimeShamirTapePrivacy.shamir_private hw b p J hj⟩
  · rw [Nat.mul_add]; exact Nat.add_le_add (sharing_cost ..) (recovery_cost ..)
  · intro a; simpa only [shamir_eval] using sharing_law hw b (shamirRow p) a
