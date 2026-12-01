import Definitions.Def_Foundations_SAEPSearchReadHit
namespace Foundations.SAEPSearchReadHit
open SigabaNeo Cslib ROM OAEPJournalInterpreter OAEPSharedScripts OAEPTranscriptSearch
open OAEPChecksumSearch OAEPChallengeReadHit
open OAEPPlusROM
open Cslib.Probability Cslib.Interactive OAEPSharedPorts
open scoped ENNReal
theorem _root_.solution (w : Widths) (st altered : ROM.State) (m r : Word) (hr : r.length=w.seed)
    (same : ∀ z,z∉targets m r → st.table.lookup z=altered.table.lookup z)
    (F : Word → Word) (bit : Bool) (A : Machine 3) (input : Word) (s : Saved) :
    let trigger := exposed w m r
    let L := marked trigger (port w st F bit)
    let H := marked trigger (port w altered F bit)
    CloseTo (A.runWith L input (s,false)) (A.runWith H input (s,false))
      (((A.runWith L input (s,false)).toOuterMeasure {z | z.2.2=true}) +
        A.time*((2:ℝ≥0∞)^w.seed)⁻¹) := by
  exact SAEPSearchReadHit.adaptive w st altered m r hr same F bit A input s
end Foundations.SAEPSearchReadHit
