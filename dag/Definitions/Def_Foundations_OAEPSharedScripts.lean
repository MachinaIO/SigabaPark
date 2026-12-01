import Definitions.Def_Foundations_OAEPJournalInterpreter
import Definitions.Def_Foundations_OAEPChecksumTables
/-! Raw-query implementations of the two checksum paddings. Interpreting a
script against the lazy ROM retains every original state change. Its eager
interpretation is the deterministic masking or unmasking calculation. -/
namespace Foundations.OAEPSharedScripts
open Cslib SigabaNeo ROM OAEPPlusROM OAEPJournalInterpreter

def ask (a b : Bool) (n : ℕ) (x : Word) : Script Word := do
  let v ← ProbOracleComp.query (false,a::b::x)
  return v.take n

def padScript (sa : Bool) (w : Widths) (m r : Word) : Script Word := do
  if sa then
    let t ← ask false true w.tag (m++r)
    let h ← ask false false (w.msg+w.tag) r
    return OTP.xorWord (m++t) h++r
  else
    let g ← ask false false w.msg r
    let t ← ask false true w.tag (r++m)
    let s := OTP.xorWord m g++t
    let h ← ask true false w.seed s
    return s++OTP.xorWord r h

def readScript (sa : Bool) (w : Widths) (x : Word) : Script (Option Word) := do
  if x.length≠w.msg+w.tag+w.seed then return none
  let s := x.take (w.msg+w.tag)
  let t := x.drop (w.msg+w.tag)
  if sa then
    let h ← ask false false (w.msg+w.tag) t
    let u := OTP.xorWord s h
    let m := u.take w.msg
    let b ← ask false true w.tag (m++t)
    return if u.drop w.msg=b then some m else none
  else
    let h ← ask true false w.seed s
    let r := OTP.xorWord t h
    let g ← ask false false w.msg r
    let m := OTP.xorWord (s.take w.msg) g
    let b ← ask false true w.tag (r++m)
    return if s.drop w.msg=b then some m else none

theorem lazy_ask (w : Widths) (a b : Bool) (n : ℕ) (x : Word) (st : ROM.State) :
    lazyRun (params w) (ask a b n x) st=call w a b n x st := by
  simp [ask,lazyRun,call,OAEPMaskingROM.call,OAEPMaskingROM.code,PMF.map];rfl

theorem lazy_seal (sa : Bool) (w : Widths) (m r : Word) (st : ROM.State) :
    lazyRun (params w) (padScript sa w m r) st=(if sa then saepPad else pad) w m r st := by
  cases sa <;> simp only [padScript,Bool.false_eq_true,ite_false,ite_true,lazyRun,
    ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure] <;>
    simp only [saepPad,pad,StateT.bind,StateT.pure,bind,pure,←lazy_ask,lazyRun] <;> rfl

theorem lazy_unseal (sa : Bool) (w : Widths) (x : Word) (st : ROM.State) :
    lazyRun (params w) (readScript sa w x) st=(if sa then saepUnpad else unpad) w x st := by
  cases sa <;> by_cases fit : x.length=w.msg+w.tag+w.seed <;>
    simp only [readScript,Bool.false_eq_true,ite_false,ite_true,fit,ne_eq,not_true_eq_false,
      not_false_eq_true,lazyRun,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,
      saepUnpad,unpad] <;> simp only [StateT.bind,StateT.pure,bind,pure,←lazy_ask,lazyRun] <;> rfl

theorem eager_ask (w : Widths) (t : ETable (params w)) (a b : Bool) (n : ℕ) (x : Word) :
    eager (params w) t (ask a b n x)=PMF.pure ((OAEPHonestChecks.rawAt w t (a::b::x)).take n) := by
  simp [eager,ask,ProbOracleComp.query,OracleComp.sumHandler,raw,OAEPHonestChecks.rawAt]

theorem eager_seal (sa : Bool) (w : Widths) (t : ETable (params w)) (m r : Word) :
    eager (params w) t (padScript sa w m r) =
      PMF.pure (OAEPChecksumSearch.word sa (OAEPChecksumTables.g sa w t)
        (OAEPChecksumTables.h w t) (OAEPHonestChecks.sumAt w t) r m) := by
  cases sa <;> simp [eager,padScript,ask,ProbOracleComp.query,OracleComp.sumHandler,raw,
    OAEPChecksumSearch.word,oaep,saep,OAEPChecksumTables.g,OAEPChecksumTables.h,
    OAEPHonestChecks.sumAt,OAEPHonestChecks.rawAt,Probability.PMF.monad_bind_eq_bind]

theorem eager_unseal (sa : Bool) (w : Widths) (t : ETable (params w)) (x : Word) :
    eager (params w) t (readScript sa w x)=PMF.pure (if x.length=w.msg+w.tag+w.seed then
      OAEPChecksumSearch.read sa w (OAEPChecksumTables.g sa w t) (OAEPChecksumTables.h w t)
        (OAEPHonestChecks.sumAt w t) x else none) := by
  cases sa <;> by_cases fit : x.length=w.msg+w.tag+w.seed <;>
    simp [eager,readScript,ask,ProbOracleComp.query,OracleComp.sumHandler,raw,fit,
      OAEPChecksumSearch.read,readOAEP,readSAEP,OAEPChecksumTables.g,OAEPChecksumTables.h,
      OAEPHonestChecks.sumAt,OAEPHonestChecks.rawAt,Probability.PMF.monad_bind_eq_bind]
end Foundations.OAEPSharedScripts
