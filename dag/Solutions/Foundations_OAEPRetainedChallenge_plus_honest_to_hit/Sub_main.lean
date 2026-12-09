import Definitions.Def_Foundations_OAEPRetainedChallenge
namespace Foundations.OAEPRetainedChallenge
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPJournalInterpreter OAEPChallengeReadHit
open scoped ENNReal
theorem _root_.solution {α : Type} (w : OAEPPlusROM.Widths) (m : Word) (hm : m.length=w.msg) (s : ROM.State)
    (next : Word → Script α) :
    let p := OAEPPlusROM.params w
    let n := w.msg+w.tag
    let real := (uniformWord w.seed).bind fun r => (OAEPPlusROM.pad w m r s).bind
      fun a => (lazyRun p (next a.1) a.2).map Prod.fst
    CloseTo real (ideal true p w.seed n s next) ((s.table.length*(1/2^w.seed:ℝ≥0∞)+s.table.length*(1/2^n:ℝ≥0∞))+
      risk true p w.seed n s next (fun r => {false::false::r,false::true::(r++m)})) := by
  exact OAEPRetainedChallenge.plus w m hm s next
end Foundations.OAEPRetainedChallenge
