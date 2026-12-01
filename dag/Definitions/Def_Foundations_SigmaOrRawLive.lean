import Definitions.Def_Foundations_SigmaOrRawResult

namespace Foundations.SigmaOrRawLive
open SigabaNeo Cslib IDHostCircuit SigmaActiveFiveGame
open SigmaOrRawIndex (Args domain)
open SigmaOrRawPrepared (Word slot next rq ok ix)
theorem decode (j : ℕ) (c : Word) :
    ok (encodeTuple [unary j,c])=encodeTuple [unary j,c] := by
  have valid := (SigmaOrRawResponse.exact_decode _).mpr ⟨j,c,EtM.decodeArgs_pair ..⟩
  simp [ok,SigmaOrRawResponse.checked,valid]
theorem live (i : Args) (M : Machine) (s : Bank) (j : ℕ) (c st : Word)
    (fit : (encodeTuple [false::pack s,encodeTuple [unary j,c]]).length ≤ i.N)
    (space : s.length < i.T) (live : s[j]?=some (some st)) :
    (SigmaOrRawAnswer.stage i M).M.run (encodeTuple [false::pack s,encodeTuple [unary j,c]])=
      (M.run (i.rq++encodeTuple [st,c])).map (fun z => encodeTuple [nth 0 z,false::pack (s.set j none)]) := by
  let q := encodeTuple [unary j,c]
  have size := (List.getElem?_eq_some_iff.mp live).1
  have jT : j ≤ i.T := by omega
  have ixv : ix q=unary j := by simp [ix,q,decode,nth_tuple,List.getD]
  have cv : nth 1 (ok q)=c := by simp [q,decode,nth_tuple,List.getD]
  have tagv : slot i s q=true::st := by
    rw [slot,ixv,pack,IDHostSelect.framed _ _ _ jT]
    simp [List.getD,List.getElem?_map,live,tag]
  let x : domain.D i := ⟨_,fit⟩
  obtain ⟨_,_,_,_,_,_,_,vw⟩ := SigmaOrRawAnswerWires.extract i false s q fit
  have cap := SigmaOrRawAnswerTerms.writeArgs.fits i x
  change SigmaOrRawAnswerTerms.writeArgs.value i x=encodeTuple [ix q,pack s,[]] at vw
  rw [vw,ixv] at cap
  have nw : next i s q=pack (s.set j none) := by
    rw [next,ixv];exact SigmaOrRawRetire.live _ _ _ _ jT size cap
  have h := SigmaOrRawResult.run i M false s q fit space.le
  have ne : q.isEmpty=false := by simp [q,Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame]
  have c2 : nth 1 q=c := by simp [q,nth_tuple,List.getD]
  simpa [rq,tagv,cv,c2,SigmaOrRawAnswerGate.out,show ¬ i.T ≤ s.length by omega,
    show ok q=q from decode j c,ne,nw,Tape.hd] using h
theorem invalid (i : Args) (M : Machine) (b : Bool) (s : Bank) (q : Word)
    (fit : (encodeTuple [b::pack s,q]).length ≤ i.N) (cap : s.length ≤ i.T)
    (bad : ¬ ∃ j c,decodeArgs 2 q=some [unary j,c]) :
    (SigmaOrRawAnswer.stage i M).M.run (encodeTuple [b::pack s,q])=PMF.pure (encodeTuple [[],b::pack s]) := by
  have rej : ok q=[] := by
    simp [ok,SigmaOrRawResponse.checked,show ¬SigmaOrRawResponse.valid q from fun h => bad ((SigmaOrRawResponse.exact_decode q).mp h)]
  rw [SigmaOrRawResult.run i M b s q fit cap]
  simp [SigmaOrRawAnswerGate.out,rej,PMF.map_const,Function.const_def]
end Foundations.SigmaOrRawLive
