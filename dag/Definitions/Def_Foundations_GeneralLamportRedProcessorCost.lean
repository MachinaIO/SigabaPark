import Definitions.Def_Foundations_GeneralLamportRedCoreCost
import Definitions.Def_Foundations_GeneralLamportRedDistinguish
import Definitions.Def_Foundations_GeneralLamportRedPlant
import Definitions.Def_Foundations_GeneralLamportRedOutput
import Definitions.Def_Foundations_GeneralLamportRedScanCost
namespace Foundations.GeneralLamport.Native.RedProcessorCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP ElGamalM
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot MerkleBounds RedCoreCost

theorem mapClock : P (fun x => LamportEntryU.clock (owWord x.a.level x.a.p.outLen) x.a.p.outLen x.a.ids.length (RedTable.width x.a)) := by
  have h_owpw := owpw
  have h_w := w
  have h_n := n
  have h_Wbound := Wbound
  simp only [LamportEntryU.clock]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem mapB : P (fun x => (RedTable.mapS x.a).bound) := by
  have h_mapClock := mapClock
  have h_ow := ow
  have h_w := w
  have h_n := n
  have h_owpw := owpw
  change P (fun x => Resources.mapBound (owWord x.a.level x.a.p.outLen) x.a.p.outLen x.a.ids.length (RedTable.width x.a)*(x.a.g.machine IterOneWay.Alg.eval).cost^6)
  unfold Resources.mapBound
  simp only [LamportMap.stepCost,LamportMap.finCost]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem entry : P (fun x => (RedTable.enterS x.a).bound) := by
  have h_owpw := owpw
  have h_w := w
  have h_n := n
  have h_Wbound := Wbound
  simp only [RedTable.enterS,enterCost,LamportEntryU.cap,pairBound]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem dup : P (fun x => (RedTable.duplicate x.a).bound) := by
  have h_Wbound := Wbound
  simp only [RedTable.duplicate]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem fr : P (fun x => (RedTable.frames x.a.p.outLen x.a.ids.length).bound) := by
  have h_w := w
  have h_n := n
  simp only [RedTable.frames]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem assemble : P (fun x => (RedTable.assemble x.a).bound) := by
  have h_span := span
  have h_pw := pw
  simp only [RedTable.assemble,route,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem table : P (fun x => (RedTable.start x.a).bound) := by
  have h_mapB := mapB
  have h_entry := entry
  have h_dup := dup
  have h_fr := fr
  have h_assemble := assemble
  simp only [RedTable.start,ShamirRoot.seq]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem Npoly : P (fun x => RedScore.N x.a) := by
  have h_span := span
  have h_Wbound := Wbound
  have h_pw := pw
  simp only [RedScore.N,Candidate.width]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem scan : P (fun x => Candidate.scanBound x.a) := by
  have h_v := v
  have h_Wbound := Wbound
  simp only [Candidate.scanBound,Candidate.width]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem bad : P (fun x => (Candidate.badSig x.a).length) := by
  have h_Wbound := Wbound
  simp only [Candidate.badSig,List.length_replicate,Candidate.width]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem fallback : P (fun x => (Candidate.fallback x.a).length) := by
  have h_zero := zero
  have h_bad := bad
  simp only [Candidate.fallback,PRFMAC.length_two]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem program : P (fun x => (Candidate.program x.a).pcount) :=
  ((scan.add fallback).add (MerkleBounds.const 3)).of_le (fun x => Candidate.program_count x.a)

theorem cand : P (fun x => (Candidate.machine x.a (4*RedScore.N x.a+10)).bound) := by
  have h_program := program
  have h_Npoly := Npoly
  simp only [Candidate.machine]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem clamp : P (fun x => (RedDistinguish.clamp x.a).bound) := by
  have h_Npoly := Npoly
  simp only [RedDistinguish.clamp]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem dec : P (fun x => (RedDistinguish.decode x.a).bound) := by
  have h_Npoly := Npoly
  simp only [RedDistinguish.decode,LamportPostU.safeP,LamportPostU.unpackP,HashSignHQ.progU,pcount,HashSignLoops.pcount_revN,HashSignLoops.pcount_ddN,pcount_frmN,pcount_putW,PRFMAC.length_two,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem empty : P (fun x => (RedScore.emptyState x.a).length) := by
  have he (a : Config) : (RedScore.pk a (RedScore.dummy a)).length=RedHandler.pubLimit a :=
    RedDistinguish.skey a _ (by simp [RedScore.dummy]) (by
      intro z hz;obtain rfl := List.eq_of_mem_replicate hz;simp [VerifyPack.fill])
  have hp := pub
  simp only [RedScore.emptyState,RedHandler.state,PRFMAC.length_three,he,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem opener : P (fun x => (RedScore.openP x.a).bound) := by
  have h_Npoly := Npoly
  have h_empty := empty
  simp only [RedScore.openP,route,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem writer : P (fun x => (RedScore.writer x.a).bound) := by
  have h_Npoly := Npoly
  have h_bad := bad
  simp only [RedScore.writer,route,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem writerCode : P (fun x => ((RedScore.writer x.a).code 0).pcount) :=
  ((MerkleBounds.const 2).mul writer).of_le (fun x => by simpa using (RedScore.writer x.a).count 0)

theorem prepare : P (fun x => (RedScore.prep x.a).bound) := by
  have h_writerCode := writerCode
  have h_Npoly := Npoly
  simp only [RedScore.prep,RedScore.prepP,pcount,pcount_putW,pcount_appendP,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem verifier : P (fun x => (RedScore.verify x.a).bound) := by
  obtain ⟨c,d,h⟩ := Verify.poly
  exact ⟨c,d,fun x => h x.a.resources⟩

theorem backend : P (fun x => (RedScore.backend x.a).bound) := by
  have h_opener := opener
  have h_prepare := prepare
  have h_verifier := verifier
  simp only [RedScore.backend,ShamirRoot.seq]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem finish : P (fun x => (RedDistinguish.finish x.a).bound) := by
  have h_clamp := clamp
  have h_dec := dec
  have h_cand := cand
  have h_Npoly := Npoly
  have h_backend := backend
  simp only [RedDistinguish.finish,ShamirRoot.seq,first,Carry.onFirstFactor]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)


abbrev Ix := (a : Config) × Position.Idx a
abbrev lift (x : Ix) : Arg := ⟨x.1,some x.2⟩
abbrev Q := Poly (fun x : Ix => sz (lift x))

theorem via {f : Arg→ℕ} (h : P f) : Q (fun x => f (lift x)) := by
  obtain ⟨c,d,h⟩ := h;exact ⟨c,d,fun x => h (lift x)⟩

theorem index : Q (fun x => x.2.val) :=
  (via n).of_le (fun x => x.2.isLt.le)


theorem sample : Q (fun x => (RedPlant.sample x.1).bound) := by
  have h_n := via n
  have h_w := via w
  simp only [RedPlant.sample,RedPlant.count]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem pubTable : Q (fun x => (RedPlant.publicTable x.1).bound) := by
  have h_mapB := via mapB
  have h_entry := via entry
  have h_dup := via dup
  have h_fr := via fr
  simp only [RedPlant.publicTable,ShamirRoot.seq]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem unpack : Q (fun x => (RedPlant.unpack x.1).bound) := by
  have h_span := via span
  simp only [RedPlant.unpack,route,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem place : Q (fun x => (RedPlant.place x.1 x.2).bound) := by
  have h_span := via span
  have h_pw := via pw
  have h_w := via w
  have h_index := index
  simp only [RedPlant.place,RedPlant.replace,route,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem plant : Q (fun x => (RedPlant.machine x.1 x.2).bound) := by
  have h_span := via span
  have h_sample := sample
  have h_pubTable := pubTable
  have h_unpack := unpack
  have h_place := place
  simp only [RedPlant.machine,ShamirRoot.seq,first,Carry.onFirstFactor]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem out : Q (fun x => (RedOutput.takeOutput x.1).bound) := by
  have h_Npoly := via Npoly
  simp only [RedOutput.takeOutput,route,tuple,blank,test,lit,framed,field,slice,cat,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem extract : Q (fun x => (RedExtract.stage x.1 x.2).bound) := by
  have h_w := via w
  have h_span := via span
  have h_index := index
  simp only [RedExtract.stage,RedExtract.prog,RedExtract.take,RedExtract.advance,pcount_rep,pcount,pcount_dropL,pcount_rdN,List.length_cons,List.length_nil]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem post : Q (fun x => (RedOutput.finish x.1 x.2).bound) := by
  have h_clamp := via clamp
  have h_dec := via dec
  have h_span := via span
  have h_ep := via ep
  have h_out := out
  have h_extract := extract
  simp only [RedOutput.finish,ShamirRoot.seq,first,RedHandler.enc,Carry.onFirstFactor]
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

end Foundations.GeneralLamport.Native.RedProcessorCost
