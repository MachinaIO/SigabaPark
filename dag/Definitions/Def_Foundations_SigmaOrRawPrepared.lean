import Definitions.Def_Foundations_SigmaOrRawRetire
import Definitions.Def_Foundations_SigmaOrRawAnswer

namespace Foundations.SigmaOrRawPrepared
open SigabaNeo Cslib ShamirRoot IDHostCircuit SigmaActiveFiveGame
open SigmaOrRawIndex (Args domain)
open SigmaOrRawAnswerTerms (saved writeArgs update)
abbrev Word := List Bool
def ok := SigmaOrRawResponse.checked
def ix (q : Word) := nth 0 (ok q)
def slot (i : Args) (s : Bank) (q : Word) := IDHostSelect.walk i.T (ix q) (pack s)
def rq (i : Args) (s : Bank) (q : Word) := i.rq++encodeTuple [(slot i s q).tail,nth 1 (ok q)]
noncomputable def next (i : Args) (s : Bank) (q : Word) :=
  SigmaOrRawRetire.result (writeArgs.gate i).bound i.T (ix q) (pack s)
def ctx (b : Bool) (s : Bank) (q slot bank : Word) :=
  encodeTuple [unary s.length,b::pack s,ok q,slot,bank]
theorem index_run (i : Args) (b : Bool) (s : Bank) (q : Word) (fit : (encodeTuple [b::pack s,q]).length ≤ i.N) (cap : s.length ≤ i.T) :
    (SigmaOrRawIndex.index i).M.run (encodeTuple [b::pack s,q])=PMF.pure (unary s.length) := by
  let x : domain.D i := ⟨_,fit⟩
  obtain ⟨_,v,_⟩ := SigmaOrRawAnswerWires.extract i b s q fit
  let g := SigmaOrRawIndex.bank.gate i
  have h := SigmaOrRawIndex.bank.fits i x
  change SigmaOrRawIndex.bank.value i x=pack s at v
  rw [v] at h
  have start := (SigmaOrRawIndex.bank.run i x).trans (congrArg PMF.pure v)
  exact (followed g (SigmaOrRawCount.stage g.bound i.T) _ _ start).trans (by
    simpa only [pack,List.length_map,Nat.min_eq_right cap] using SigmaOrRawCount.law g.bound i.T (s.map tag) h)
theorem run (i : Args) (b : Bool) (s : Bank) (q : Word) (fit : (encodeTuple [b::pack s,q]).length ≤ i.N) (cap : s.length ≤ i.T) :
    (SigmaOrRawAnswer.before i).M.run (encodeTuple [b::pack s,q])=
      PMF.pure (encodeTuple [rq i s q,ctx b s q (slot i s q) (next i s q)]) := by
  let raw := encodeTuple [b::pack s,q]
  let x : domain.D i := ⟨raw,fit⟩
  let old := b::pack s
  let small := encodeTuple [ix q,pack s,[]]
  let savedWord := encodeTuple [rq i s q,encodeTuple [old,ok q,slot i s q]]
  let combined := encodeTuple [savedWord,encodeTuple [unary s.length,next i s q]]
  obtain ⟨_,_,_,_,_,_,hs,hw⟩ := SigmaOrRawAnswerWires.extract i b s q fit
  change saved.value i x=savedWord at hs
  change writeArgs.value i x=small at hw
  have se := (saved.run i x).trans (congrArg PMF.pure hs)
  have we := (writeArgs.run i x).trans (congrArg PMF.pure hw)
  let u := writeArgs.gate i
  change u.M.run raw=PMF.pure small at we
  have ub := IDHostPacket.size_of_support u raw small (by rw [we];simp)
  have ue : (update i).M.run raw=PMF.pure (next i s q) :=
    (followed u (IDSlotWrite.stage u.bound i.T) raw small we).trans (SigmaOrRawRetire.write _ _ _ _ ub)
  have ie := index_run i b s q fit cap
  let rhs := IDHostPacket.pair i.N (SigmaOrRawIndex.index i) (update i)
  have rr := IDHostPacket.pair_run i.N (SigmaOrRawIndex.index i) (update i) raw fit
  change (SigmaOrRawIndex.index i).M.run raw=_ at ie
  rw [ie,PMF.pure_bind,ue,PMF.pure_map] at rr
  change rhs.M.run raw=_ at rr
  have pair := IDHostPacket.pair_run i.N (saved.gate i) rhs raw fit
  change (saved.gate i).M.run raw=_ at se
  rw [se,PMF.pure_bind,rr,PMF.pure_map] at pair
  let p := SigmaOrRawAnswer.pre i
  change p.M.run raw=PMF.pure combined at pair
  have cb := IDHostPacket.size_of_support p raw combined (by rw [pair];simp)
  exact (followed p (SigmaOrRawAnswer.args.gate p.bound) raw combined pair).trans
    (SigmaOrRawAnswer.inputFields _ _ _ _ _ _ _ cb)
end Foundations.SigmaOrRawPrepared
