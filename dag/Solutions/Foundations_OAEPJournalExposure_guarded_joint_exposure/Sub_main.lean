import Definitions.Def_Foundations_OAEPJournalExposure
namespace Foundations.OAEPJournalExposure
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPChallengeReadHit
open OAEPRightExposure
open scoped ENNReal
theorem _root_.solution {α : Type} (h z Q : ℕ) (d : Word) (hd : d.length=z) (s : ROM.State)
    (next : Word → Script α) (hq : Budget false (OAEPMaskingROM.params h z) h z Q s next) :
    let p := OAEPMaskingROM.params h z
    CloseTo ((uniformWord h).bind fun r => (OAEPMaskingROM.pad h z r d s).bind
      fun a => (lazyRun p (next (OAEPData.word h z a.1)) a.2).map Prod.fst)
      (OAEPRetainedChallenge.ideal false p h z s next)
      ((s.table.length*(1/2^h:ℝ≥0∞)+s.table.length*(1/2^z:ℝ≥0∞))+
        (joint false p h z d s next + Q*(1/2^h:ℝ≥0∞))) := by
  exact OAEPJournalExposure.guarded h z Q d hd s next hq
end Foundations.OAEPJournalExposure
