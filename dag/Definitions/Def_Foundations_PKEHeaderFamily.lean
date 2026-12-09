import Definitions.Def_Foundations_PKEHeaderDecRoutine
import Definitions.Def_Foundations_HashSign_SCostKit

/-! Four concrete header forwarding routines inlined into a single ordinary CCA adversary. -/
set_option maxHeartbeats 1000000
namespace Foundations.PKE.HeaderDriver
open SigabaNeo Cslib MRoutine EtMR AuthenticatedHeader HeaderRelay
noncomputable def family (p : Params) (D T C Q : ℕ) (single : Bool) :
    Fin 4 → Relay.FwdRoutine (nT (HashSignS.padM 0)) 2 :=
  let M := HashSignS.padM 0
  ![HeaderEncCall.machine M p D T C Q single,HeaderDecCall.machine M p D T C Q single,
    fetch M p (storeCap D T C Q),setup M D T C Q]

noncomputable def reduce (p src : Params) (I : Impl sig) (D : ℕ) (single : Bool) (A : Machine 2) :=
  let H := family p D A.time (cost I+1) (base p src I A).time single
  adversary p src I A H (∑ o, (H o).time)

theorem reduction_exact (p src : Params) (I : Impl sig) (D : ℕ) (single b : Bool) (A : Machine 2)
    (hd : Domain p src D) (hc : Correct src I) :
    outputsOne (ccaExp src I single b (reduce p src I D single A)) =
    outputsOne (HeaderExperiment.game p src I D single b A) := by
  let H := family p D A.time (cost I+1) (base p src I A).time single
  apply experiment_of_runs p src I D single b A hd hc H (∑ o, (H o).time)
  · intro o;exact Finset.single_le_sum (f := fun j => (H j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  · intro k hk o w s hw hs
    have host := host_length src I single b k.1 k.2
    fin_cases o
    · exact HeaderEncCall.joint_runs _ _ _ _ _ _ _ _ host w s hw hs
    · exact HeaderDecCall.joint_runs _ _ _ _ _ _ _ _ host w s hw hs
    · exact fetch_runs _ _ _ _ _ _ _ _ w s hs
    · exact setup_runs _ _ _ _ _ _ _ _ w s hw hs

end Foundations.PKE.HeaderDriver
