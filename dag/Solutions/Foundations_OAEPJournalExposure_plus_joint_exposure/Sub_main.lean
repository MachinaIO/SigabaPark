import Definitions.Def_Foundations_OAEPJournalExposure
namespace Foundations.OAEPJournalExposure
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPChallengeReadHit
open OAEPRightExposure
open scoped ENNReal
theorem _root_.solution {α : Type} (w : OAEPPlusROM.Widths) (Q : ℕ) (m : Word) (hm : m.length=w.msg)
    (s : ROM.State) (next : Word → Script α)
    (hq : Budget true (OAEPPlusROM.params w) w.seed (w.msg+w.tag) Q s next) :
    let p := OAEPPlusROM.params w
    let n := w.msg+w.tag
    CloseTo ((uniformWord w.seed).bind fun r => (OAEPPlusROM.pad w m r s).bind
      fun a => (lazyRun p (next a.1) a.2).map Prod.fst)
      (OAEPRetainedChallenge.ideal true p w.seed n s next)
      ((s.table.length*(1/2^w.seed:ℝ≥0∞)+s.table.length*(1/2^n:ℝ≥0∞))+
        (joint true p w.seed n m s next + Q*(1/2^w.seed:ℝ≥0∞))) := by
  exact OAEPJournalExposure.plus w Q m hm s next hq
end Foundations.OAEPJournalExposure
