import Definitions.Def_Foundations_IDResumeLaw
/-! # Canonical answer and persistent tape state for one source-machine request -/
namespace Foundations.IDResumeExecution
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit IDNormalSlot IDResumeCircuit IDResumeRegisters IDResumeLaw
open SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM
open IDRequestRoute (Arg input slot)
set_option maxHeartbeats 900000 in
theorem execution {h : ℕ} (i : Arg) (ch : Fin 4) (q : W) (s : IDSessionResume.State i.r h)
    (c : IDNamedFork.C h) (g : W → W → W → Prop) (hit : Bool) (ok : ValidBit g s.1.1.2 q hit)
    (cap : (packet q s c hit).length ≤ i.N) :
    ((post ch).gate i).M.run (packet q s c hit)=PMF.pure
      (let a := IDSessionResume.next g ch q s c;encodeTuple [a.1,word a.2]) := by
  obtain ⟨⟨⟨b,ss⟩,ts⟩,log⟩ := s
  let x : input.D i := ⟨_,cap⟩
  let u := root input
  let qw := u.atField 0
  let state := u.atField 1
  let cw := u.atField 2
  let bit := u.atField 3
  have fields (n : ℕ) : (u.atField n).value i x =
      [q,word (((b,ss),ts),log),List.ofFn c,[hit]].getD n [] :=
    (value_at ..).trans (nth_tuple ..)
  have fq : qw.value i x=q := fields 0
  have fc : cw.value i x=List.ofFn c := fields 2
  have fb : bit.value i x=[hit] := fields 3
  have st (n : ℕ) : (state.atField n).value i x =
      [[b],bank ss,encodeTuple ts,encodeTuple (log.map entry)].getD n [] := by
    rw [value_at];change nth n ((u.atField 1).value i x)=_
    rw [fields];exact nth_tuple .. 
  have phase : (state.atField 0).value i x=[b] := st 0
  have rows : (state.atField 1).value i x=bank ss := st 1
  have stream : (state.atField 2).value i x=encodeTuple ts := st 2
  have hist : (state.atField 3).value i x=encodeTuple (log.map entry) := st 3
  have tail : ((state.atField 2).part false).value i x=encodeTuple ts.tail := by
    change dropFrame ((state.atField 2).value i x)=_;rw [stream,tailStream]
  have headS : ((state.atField 2).atField 0).value i x=ts.headD [] := by rw [value_at,stream,headStream]
  have lit (t : W) : (literal input t).value i x=t := rfl
  have sel (a b c d : Wire input) : (IDMarkedDispatch.choose a b c d).value i x=
      if a.value i x=b.value i x then c.value i x else d.value i x := rfl
  have pair (a b : Wire input) : (a.pair b).value i x=encodeTuple [a.value i x,b.value i x] := rfl
  have tu (ws : List (Wire input)) := tuple_value ws i x
  have dec := decoded Arg.r IDRequestRoute.pr qw i x
  rw [fq] at dec
  dsimp only [qw,u,state] at dec phase rows tail hist headS
  apply ((post ch).run i x).trans
  apply congrArg PMF.pure
  change (post ch).value i x=_
  by_cases z : ch=0
  · cases b <;> simp only [post,if_pos z,sel,lit,pair,tu,List.map_cons,List.map_nil,
      phase,rows,tail,hist,headS,IDSessionResume.next,word] <;> rfl
  by_cases a : ch=1
  · cases b <;> simp only [post,if_neg z,if_pos a,sel,lit,pair,tu,List.map_cons,List.map_nil,
      phase,rows,tail,hist,IDSessionResume.next,word] <;> rfl
  cases b with
  | false =>
    simp only [post,if_neg z,if_neg a,sel,lit,pair,tu,List.map_cons,List.map_nil,phase,rows,tail,hist,
      IDSessionResume.next,word];rfl
  | true =>
    cases e : IDRepeatedHost.readSlot (r:=i.r) q with
    | none =>
      simp only [post,if_neg z,if_neg a,sel,lit,pair,tu,List.map_cons,List.map_nil,phase,dec,e,rows,tail,hist,
        IDSessionResume.next,word];rfl
    | some pr =>
      obtain ⟨j,m⟩ := pr
      have canon := (IDMarkedDispatch.read_iff ..).mp e
      have ne : q≠[] := by rw [canon];simp [encodeTuple_cons,frame]
      have idx : (qw.atField 0).value i x=unary j := by rw [value_at,fq,canon,nth_tuple];rfl
      have msg : (qw.atField 1).value i x=m := by rw [value_at,fq,canon,nth_tuple];rfl
      let old := lookup Arg.r IDRequestRoute.pr (qw.atField 0) (state.atField 1)
      have row : old.value i x=slot (ss j) := by
        change IDHostSelect.walk i.r ((qw.atField 0).value i x) ((state.atField 1).value i x)=_
        rw [idx,rows,bank,IDHostSelect.framed _ _ _ j.isLt.le]
        simp [List.getD,j.isLt]
      let args := tupleW [old,qw.atField 1,cw,bit]
      have enc : args.value i x=IDSlotTransition.inp (ss j) m (List.ofFn c) hit := by
        simp only [args,tu,List.map_cons,List.map_nil,row,msg,fc,fb,IDSlotTransition.inp]
      let opening : Bool := decide (ch=2)
      let result := applyRaw args (IDSlotTransition.gate opening)
      let ans := IDSlotTransition.transfer opening (ss j) m c hit
      have localOut : result.value i x=encodeTuple [ans.1,slot ans.2] := localValue args opening (ss j) m c hit i x enc
      have ansW : (result.atField 0).value i x=ans.1 := by rw [value_at,localOut,nth_tuple];rfl
      have rowW : (result.atField 1).value i x=slot ans.2 := by rw [value_at,localOut,nth_tuple];rfl
      have updated := IDBankPatch.value Arg.r IDRequestRoute.pr (qw.atField 0) (state.atField 1) (result.atField 1) i x j
        (List.ofFn fun k => slot (ss k)) (by simpa using j.isLt) idx rows
      rw [rowW,←bank_set] at updated
      have addLog : ((state.atField 3).cat (tupleW [tupleW [qw.atField 1,cw]])).value i x =
          encodeTuple ((log++[(m,c)]).map entry) := by
        change (state.atField 3).value i x++(tupleW [tupleW [qw.atField 1,cw]]).value i x=_
        simp only [tu,List.map_cons,List.map_nil,msg,fc,grow,entry];rw [show (state.atField 3).value i x = _ from hist]
      have active : ([true] : W)≠[] := by decide
      have cond (p : Prop) [Decidable p] (f g : Wire input) : (if p then f else g).value i x =
        if p then f.value i x else g.value i x := by split <;> rfl
      dsimp only [qw,cw,bit,u,state,old,args,result,opening] at ansW updated row addLog
      simp only [post,if_neg z,if_neg a,sel,lit,phase,dec,e,Option.isSome_some,ite_true,ne,ite_false,
        pair,tu,List.map_cons,List.map_nil,ansW,updated,tail,hist,cond,row,addLog,
        IDSessionResume.next,word]
      by_cases ch2 : ch=2
      · cases stj : ss j <;> simp [ans,opening,ch2,IDSlotTransition.transfer,stj,slot,openReply,encodeTuple_cons,frame]
        all_goals rw [←stj,Function.update_eq_self]
      · have equal : ans=finish g (ss j) m := by
          simpa [ans,opening,ch2] using localEq g (ss j) m c hit (fun t d z h₁ h₂ => ok j m t d z e h₁ h₂)
        simp [ch2,equal]
end Foundations.IDResumeExecution
