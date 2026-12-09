import Definitions.Def_Foundations_SigmaOrRawAnswerTerms
import Definitions.Def_Foundations_SigmaOrRawAnswerGate

namespace Foundations.SigmaOrRawAnswerWires
open SigabaNeo SigabaNeo.Tape.Prog Cslib MerkleBounds ShamirRoot SigmaActiveFiveGame IDHostCircuit
open SigmaOrRawIndex (Args domain state bank request dropPhase)
open SigmaOrRawCheckWire (checked query)
open SigmaOrRawAnswerTerms
theorem extract (i : Args) (b : Bool) (s : Bank) (q : List Bool) (cap : (encodeTuple [b::pack s,q]).length ≤ i.N) :
    let x : domain.D i := ⟨encodeTuple [b::pack s,q],cap⟩
    let ok := SigmaOrRawResponse.checked q
    let ix := nth 0 ok
    let tag := IDHostSelect.walk i.T ix (pack s)
    (state.value i x=b::pack s) ∧ bank.value i x=pack s ∧ checked.value i x=ok ∧
      index.value i x=ix ∧ tagged.value i x=tag ∧ args.value i x=i.rq++encodeTuple [tag.tail,nth 1 ok] ∧
      saved.value i x=encodeTuple [i.rq++encodeTuple [tag.tail,nth 1 ok],encodeTuple [b::pack s,ok,tag]] ∧
      writeArgs.value i x=encodeTuple [ix,pack s,[]] := by
  intro x ok ix tag
  have st : state.value i x=b::pack s := by rw [SigmaOrRawIndex.state,value_at];exact nth_tuple .. |>.trans (by rfl)
  have ba : bank.value i x=pack s := congrArg List.tail st
  have qe : query.value i x=q := by rw [SigmaOrRawCheckWire.query,value_at];exact nth_tuple .. |>.trans (by rfl)
  have ck : checked.value i x=ok := congrArg SigmaOrRawResponse.checked qe
  have ixv : index.value i x=ix := (value_at checked 0 i x).trans (congrArg (nth 0) ck)
  have cv : chal.value i x=nth 1 ok := (value_at checked 1 i x).trans (congrArg (nth 1) ck)
  have tg : tagged.value i x=tag := congrArg₂ (IDHostSelect.walk i.T) ixv ba
  have tl : (dropPhase tagged).value i x=tag.tail := congrArg List.tail tg
  have rq : request.value i x=i.rq := rfl
  have av : args.value i x=i.rq++encodeTuple [tag.tail,nth 1 ok] := by
    change request.value i x++(tupleW _).value i x=_
    rw [rq,tuple_value];simp only [List.map_cons,List.map_nil,tl,cv]
  refine ⟨st,ba,ck,ixv,tg,av,?_,?_⟩
  · simp only [saved,context,tuple_value,List.map_cons,List.map_nil,av,st,ck,tg]
  · simp only [writeArgs,tuple_value,List.map_cons,List.map_nil,ixv,ba];rfl
end Foundations.SigmaOrRawAnswerWires
