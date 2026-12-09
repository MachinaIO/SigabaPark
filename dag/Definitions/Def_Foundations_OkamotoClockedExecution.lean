import Definitions.Def_Foundations_OkamotoClockedFork

namespace Foundations.OkamotoClockedExecution
open SigabaNeo Cslib DLog SigmaShares OkamotoClockedFork OkamotoClockedInverter
open SigmaMachineRewind
theorem inputWidth (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h a b : ZMod P.q) :
    (input P (P.elt h.val) (OkamotoSampledFork.packet P v h (a,b))).length=limbs2 (keyLen P) P.width := by
  simp only [input,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,List.length_append,
    Turing.MultiTapeTM.length_frame,keySize _ _ _ a b,ElGamalM.ElG.length_elt,List.length_nil,limbs2]
  omega
noncomputable def transcripts (i : Config) (y : List Bool) :=
  let B := SigmaActiveFive.machine i.pass.v i.pass.N i.pass.L i.pass.A (false,[])
  let S := IDClosedRewind.source i.pass.p i.pass.h B
  (first S (IDClosedRewind.mark i.pass.p i.pass.h B) (IDClosedRewind.clock i.pass.p i.pass.h i.pass.w B) y).bind fun s =>
    (rest S y s).bind fun a => (rest S y s).bind fun b => i.pass.E.run (encodeTuple [a,b])
theorem run (i : Config) [Fact i.P.q.Prime] (h : ZMod i.P.q) :
    (machine i).run (i.P.elt h.val)=(Okamoto.drawPair i.P.q i.t).bind fun ab =>
      let key := OkamotoSampledFork.packet i.P i.valid h ab
      let H := i.P.elt h.val
      (transcripts i (input i.P H key)).bind fun out =>
        (post i.P i.valid).M.run (encodeTuple [SigmaReplayFixedWidth.norm (pairLen i.P) out,key,H]) := by
  refine (OkamotoClockedFork.run i.P i.valid i.t (inner i) h).trans ?_
  apply congrArg (PMF.bind _)
  funext ab
  let key := OkamotoSampledFork.packet i.P i.valid h ab
  let H := i.P.elt h.val
  let y := input i.P H key
  have e : (inner i).run y=transcripts i y := SigmaActiveFiveFork.execution i.pass.p i.pass.v i.pass.N i.pass.L i.pass.h i.pass.w i.pass.A i.pass.E y
  exact congrArg (fun D : PMF (List Bool) => D.bind fun out =>
    (post i.P i.valid).M.run (encodeTuple [SigmaReplayFixedWidth.norm (pairLen i.P) out,key,H])) e
end Foundations.OkamotoClockedExecution
