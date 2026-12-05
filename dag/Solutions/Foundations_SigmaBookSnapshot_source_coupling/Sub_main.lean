import Definitions.Def_Foundations_SigmaBookSnapshot

namespace Foundations.SigmaBookSnapshot
open SigabaNeo Cslib FSSavedRun FSNativeSnapshot

theorem _root_.solution (A : Machine 1) (h : ℕ) (x : W) (j : ℕ) :
    rerun A h x j=(cut A h x j).bind (fun n =>
      let μ := after (verifier h) (decode A.machine finish n)
      μ.bind (fun z => μ.map (fun z' => (z,z')))) := by
  apply coupled <;> assumption

end Foundations.SigmaBookSnapshot
