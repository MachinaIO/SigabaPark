import Definitions.Def_Foundations_OAEPChallengeReadHit
namespace Foundations.OAEPChallengeReadHit
open SigabaNeo Cslib ROM OAEPJournalInterpreter
open Cslib.Interactive Cslib.Probability
open scoped ENNReal
theorem _root_.solution {α : Type} (w : OAEPPlusROM.Widths) (m : Word) (hm : m.length=w.msg)
    (st : ROM.State) (next : Word → Script α) :
    let p := OAEPPlusROM.params w
    let real := (uniformWord w.seed).bind fun r =>
      (OAEPPlusROM.saepPad w m r st).bind fun z => (lazyRun p (next z.1) z.2).map Prod.fst
    let ideal := (coins w).bind fun c => (lazyRun p (next (padded w m c)) st).map Prod.fst
    CloseTo real ideal (st.table.length*(1/2^w.seed:ℝ≥0∞) +
      ∑' c,coins w c*(ProbOracleComp.runWith (handler p st) (next (padded w m c)) empty).toOuterMeasure
        {z | hit {false::false::c.1,false::true::(m++c.1)} z.2}) := by
  exact OAEPChallengeReadHit.saep_challenge w m hm st next
end Foundations.OAEPChallengeReadHit
