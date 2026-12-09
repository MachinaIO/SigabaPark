import Definitions.Def_Foundations_PrimeShamirTapePrivacy

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.PrimeShamirTape Foundations.PrimeShamirTapeSchemes Cslib.Crypto.Protocols.SecretSharing

theorem Foundations.PrimeShamirTapeSchemes.additive_implementation_uniform  :
    ∃ K : ℕ, ∀ {q k w : ℕ} [Fact q.Prime], 2*q≤2^w → ∀ b : ℕ,
      (sharing w b (additiveRow (q := q) (k := k))).cost + (recovery w (fun _ : Fin (k+1) => (1:ZMod q))).cost ≤
        K*((w+work w (w+b*k) (k+1) (b*k)+10)^3 + (w*(k+1)+work w (w*(k+1)) 1 0+10)^3) ∧
      (∀ a : ZMod q, (sharing w b (additiveRow (q := q) (k := k))).run (toBits w a.val)=
        (LinearSigma.draws q b k).map (fun r => pack w (PrimeShamirSpecial.addShare r a))) ∧
      (∀ (r : Fin k → ZMod q) a, (recovery w (fun _ : Fin (k+1) => (1:ZMod q))).run
        (pack w (PrimeShamirSpecial.addShare r a))=PMF.pure (toBits w a.val)) ∧
      ∀ J : Finset (Fin (k+1)), J≠Finset.univ → ∀ a z : ZMod q, SigmaProtocol.StatClose
        (PrimeShamirTapePrivacy.view w b additiveRow J a) (PrimeShamirTapePrivacy.view w b additiveRow J z)
        ((k:ENNReal)*((q:ENNReal)/2^b)) := by
  sorry
