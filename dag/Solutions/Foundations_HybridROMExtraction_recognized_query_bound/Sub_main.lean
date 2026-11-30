import Definitions.Def_Foundations_HybridROMExtraction

namespace Foundations.HybridROMExtraction
open SigabaNeo Cslib ROM HybridROMCPA
open scoped ENNReal


theorem _root_.solution (h : ROM.Params) (p : PKE.Params) (t : TDF.Params) (I : SigabaNeo.Impl TDF.sig)
    (E : DEM) (A : Machine 2) (test : Word → Word → Word → Bool)
    (valid : ∀ a∈(TDF.draw t I).support,a.x.length≤h.maxInput)
    (correct : ∀ a∈(TDF.draw t I).support,∀ w,test a.pk a.y w=true ↔ w=a.x) :
    let μ := source t I
    advantage h p μ E A true ≤ advantage h p μ E A false +
      2 * max (recovered h p μ E A test true) (recovered h p μ E A test false) := by
  exact tdf_gap h p t I E A test valid correct

end Foundations.HybridROMExtraction
