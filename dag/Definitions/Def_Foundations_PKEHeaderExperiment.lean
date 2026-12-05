import Definitions.Def_Foundations_PKEHeaderRelay

/-! Key generation and the final decision for the §12.7 associated-data game.
The reduction has identical acceptance probability in both challenge worlds.
The ordinary CCA oracle retains its own serialized-ciphertext replay rule. -/
namespace Foundations.PKE.HeaderExperiment
open SigabaNeo Cslib AuthenticatedHeader HeaderRelay
noncomputable def game (p src : Params) (I : Impl sig) (D : ℕ) (single b : Bool) (A : Machine 2) :=
  (keyGen src I).bind fun k => A.runWith (oracle p src I D k.1 k.2 single b) (view p k.1) []
noncomputable def relay (p src : Params) (I : Impl sig) (D : ℕ) (single b : Bool) (A : Machine 2) :=
  (keyGen src I).bind fun k =>
    A.runWith (handler p D (ccaOracle src I single b k.1 k.2) single) (view p k.1) (merge [])

theorem full (p src : Params) (I : Impl sig) (D : ℕ) (h : Domain p src D) (hc : Correct src I)
    (single b : Bool) (A : Machine 2) : relay p src I D single b A =
      (game p src I D single b A).map fun r => (r.1,merge r.2) := by
  rw [relay,game,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  exact adaptive p src I D h hc hk single b A _

theorem advantage (p src : Params) (I : Impl sig) (D : ℕ) (h : Domain p src D) (hc : Correct src I)
    (single : Bool) (A : Machine 2) :
    |outputsOne (game p src I D single false A) - outputsOne (game p src I D single true A)| =
    |outputsOne (relay p src I D single false A) - outputsOne (relay p src I D single true A)| := by
  rw [full p src I D h hc,full p src I D h hc]
  simp only [outputsOne,prob,PMF.toOuterMeasure_map_apply]
  rfl

end Foundations.PKE.HeaderExperiment
