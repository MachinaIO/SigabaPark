import Definitions.Def_Foundations_HashedElGamalROM

namespace Foundations.HashedElGamalROM
open SigabaNeo Cslib ROM HybridROMCPA HybridROMExtraction
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G) (enc : G ↪ Word)

theorem _root_.solution (h : ROM.Params) (p : PKE.Params) (E : DEM) (A : Machine 2) (Q : ℕ)
    (valid : ∀ s,(encaps e enc s).secret.length≤h.maxInput)
    (cap : ∀ b z,z∈(joint h p (source e enc) E b A).support → z.2.2.2.publicLog.length≤Q) :
    ∃ b j,j≤Q ∧ advantage h p (source e enc) E A true ≤ advantage h p (source e enc) E A false +
      2*Q*success e enc (solver enc h p E A b j) := by
  exact bound e enc h p E A Q valid cap

end Foundations.HashedElGamalROM
