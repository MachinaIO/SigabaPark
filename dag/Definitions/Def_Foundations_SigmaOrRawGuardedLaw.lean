import Definitions.Def_Foundations_SigmaOrRawGuardedInstall

namespace Foundations.SigmaOrRawGuardedLaw
open SigabaNeo Cslib IDHostCircuit SigmaActiveFiveGame SigmaOrRawGuardedInstall
open SigmaOrRawPlanted (Args port)
open SigmaOrRawPrepared (ix slot rq ok)
theorem answer (a : Args) (s : Bank) (j : ℕ) (c st header witness statement : Word)
    (header_eq : a.request=encodeTuple [header,witness,statement])
    (fit : (encodeTuple [false::pack s,encodeTuple [unary j,c]]).length ≤ (port a).N)
    (room : s.length < (port a).T) (live : s[j]?=some (some st)) :
    let input := encodeTuple [false::pack s,encodeTuple [unary j,c]]
    let next := false::pack (s.set j none)
    ((SigmaOrRawInstall.parts (config a)).answer).run input=
      if c.length=a.abi.h then
        ((raw a).run (encodeTuple [header,witness,statement,st,c])).map fun res => encodeTuple [nth 0 res,next]
      else PMF.pure (encodeTuple [[],next]) := by
  dsimp only
  let i := port a
  let q := encodeTuple [unary j,c]
  let msg := encodeTuple [header,witness,statement,st,c]
  have ixv : ix q=unary j := by simp [ix,q,SigmaOrRawLive.decode,nth_tuple,List.getD]
  have cv : nth 1 (ok q)=c := by simp [q,SigmaOrRawLive.decode,nth_tuple,List.getD]
  have hl := (List.getElem?_eq_some_iff.mp live).1
  have jt : j ≤ i.T := by change s.length < i.T at room;omega
  have tv : slot i s q=true::st := by
    rw [slot,ixv,pack,IDHostSelect.framed _ _ _ jt];simp [List.getD,List.getElem?_map,live,tag]
  have eq : i.rq++encodeTuple [st,c]=msg := by
    change a.request++encodeTuple [st,c]=_
    simp [header_eq,msg,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,List.append_assoc]
  have arg : rq i s q=msg := by simpa only [rq,tv,List.tail_cons,cv] using eq
  have prepare := SigmaOrRawPrepared.run i false s q fit room.le
  let ctx := SigmaOrRawPrepared.ctx false s q (slot i s q) (SigmaOrRawPrepared.next i s q)
  have len := IDHostPacket.size_of_support (SigmaOrRawAnswer.before i)
    (encodeTuple [false::pack s,q]) (encodeTuple [rq i s q,ctx]) (by rw [prepare];simp [ctx])
  have cap := (Cascade.PacketRoute.field_len [rq i s q,ctx] (rq i s q) (by simp)).trans len
  rw [arg] at cap
  have guard := SigmaOrRawGuard.run (SigmaOrRawAnswer.before i).bound a.abi.h (raw a) header witness statement st c cap
  change (norm a).M.run msg=_ at guard
  have law := SigmaOrRawLive.live i (norm a).M s j c st fit room live
  rw [eq,guard] at law
  change (SigmaOrRawAnswer.stage i (norm a).M).M.run _ = _
  by_cases ch : c.length=a.abi.h
  · simpa only [ch,ite_true] using law
  · simpa [ch,nth_tuple,List.getD] using law
end Foundations.SigmaOrRawGuardedLaw
