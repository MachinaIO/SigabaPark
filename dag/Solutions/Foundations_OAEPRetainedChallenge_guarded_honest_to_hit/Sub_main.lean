import Definitions.Def_Foundations_OAEPRetainedChallenge
namespace Foundations.OAEPRetainedChallenge
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPJournalInterpreter OAEPChallengeReadHit
open scoped ENNReal
theorem _root_.solution {α : Type} (h z : ℕ) (d : Word) (hd : d.length=z) (s : ROM.State)
    (next : Word → Script α) :
    let p := OAEPMaskingROM.params h z
    let real := (uniformWord h).bind fun r => (OAEPMaskingROM.pad h z r d s).bind
      fun a => (lazyRun p (next (OAEPData.word h z a.1)) a.2).map Prod.fst
    CloseTo real (ideal false p h z s next) ((s.table.length*(1/2^h:ℝ≥0∞)+s.table.length*(1/2^z:ℝ≥0∞))+
      risk false p h z s next (fun r => {false::r})) := by
  exact OAEPRetainedChallenge.guarded h z d hd s next
end Foundations.OAEPRetainedChallenge
