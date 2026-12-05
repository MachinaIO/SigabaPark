import Definitions.Def_Foundations_SigmaAdaptiveSuffix

namespace Foundations.SigmaAdaptiveSuffix
open SigabaNeo Cslib SigmaAdaptiveSplice

theorem book_distribution (g n : ℕ) (b p : List Bool) (hb : b.length≤g) (hp : p.length≤n) :
    (machine g n).run (job g n b p)=
      SigmaBookReplay.refreshed ⟨b.length,p.length,g-b.length,n-p.length⟩ b p := by
  sorry

end Foundations.SigmaAdaptiveSuffix
