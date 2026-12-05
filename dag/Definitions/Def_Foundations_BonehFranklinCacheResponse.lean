import Definitions.Def_Foundations_BonehFranklinBoundedPorts

/-! A shared runtime packet for the stopped hash and extraction ports.
The public source point and the answer at a reserved entry both come from
the enclosing ticket. An ordinary entry multiplies its runtime mask by
that source point. The result retains the programming bit and updated table. -/
namespace Foundations.BonehFranklin.CacheResponse
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib IndexedSimulator
open Cascade.PacketRoute Yao.PrepWriter ShamirRoot IndexedCacheTape
def join (L : ℕ) := cat (field L 1) (tuple [field L 2,field L 3])
def request (P : CP) (L : ℕ) :=
  let zero := lit (BLSBoundedSampler.word (P.val.q.log2+1) 0)
  let args := cat (test 1 0 zero (field L 2)) (tuple [field L 4,lit (P.val.curve.encPoint none)])
  tuple [args,field L 1,field L 3,field L 5]
def finish (L : ℕ) := tuple [test 2 0 (field L 4) (field L 1),field L 2,field L 3]
noncomputable def stage (P : CP) (L : ℕ) := seq (route L [1,2,3] (join L))
  (seq (route L [1,2,3,4,5] (request P L))
    (seq (first L (CurveScalar.machine P.val.curve P.val.q.log2)) (route L [1,2,3,4] (finish L))))
def input (P : CP) (r : Option (Fin P.val.q)) (s : Cache P) (base marked : Word) :=
  encodeTuple [answer P r s,base,marked]
def reply (P : CP) (a : ℕ) (marked : Word) (r : Option (Fin P.val.q)) :=
  r.elim marked (fun v => P.val.g1 (v.val*a%P.val.q))
def packet (P : CP) (a : ℕ) (marked : Word) (r : Option (Fin P.val.q)) (s : Cache P) :=
  encodeTuple [reply P a marked r,[(entry P r).1],wire P s]
def room (P : CP) (B : ℕ) := 100*(B+P.val.curve.width+P.val.q.log2+1)

attribute [local irreducible] CurveScalar.machine
set_option maxHeartbeats 600000 in
theorem run (P : CP) (B a : ℕ) (marked : Word) (r : Option (Fin P.val.q)) (s : Cache P)
    (tab : (wire P s).length≤B) (mk : marked.length≤B) :
    (stage P (room P B)).M.run (input P r s (P.val.g1 a) marked)=PMF.pure (packet P a marked r s) := by
  let L := room P B
  let base := P.val.g1 a
  let table := wire P s
  let flag := [(entry P r).1]
  let payload := (entry P r).2
  let zero := P.val.curve.encPoint none
  let v : Fin P.val.q := r.getD 0
  let regs := encodeTuple (CurveRound.registers P.val.curve P.val.q.log2 v.val (BLSArithmetic.point P a) none)
  let point := P.val.g1 (v.val*a%P.val.q)
  have plen (u : ℕ) : (P.val.g1 u).length=2*P.val.curve.width+1 := CurvePoint.point_len .. 
  have bz : zero.length=2*P.val.curve.width+1 := CurvePoint.point_len ..
  have bl : base.length=2*P.val.curve.width+1 := plen _
  have pl : point.length=2*P.val.curve.width+1 := plen _
  have vl : payload.length≤2*(P.val.q.log2+1)+1 := by
    cases r <;> simp [payload,entry,BLSBoundedSampler.word,encodeTuple_cons,encodeTuple_nil]
  have fl : flag.length=1 := rfl
  have tl : table.length≤B := tab
  have al : (answer P r s).length=2*(flag.length+payload.length+table.length)+3 := by
    simp [answer,BLSCacheMachine.output,GGM.length_encodeTuple',flag,payload,table,wire];omega
  have rl : regs.length=2*((P.val.q.log2+1)+base.length+zero.length)+3 := by
    change (encodeTuple [toBits (P.val.q.log2+1) v.val,base,zero]).length=_
    simp [GGM.length_encodeTuple'];omega
  have big (w : Word) (h : w.length≤L) : w.take L=w := List.take_of_length_le h
  have db : base.length≤L := by dsimp [L,room];omega
  have dm : marked.length≤L := by dsimp [L,room];omega
  have dt : table.length≤L := by dsimp [L,room];omega
  have dp : payload.length≤L := by dsimp [L,room];omega
  have df : flag.length≤L := by dsimp [L,room];omega
  have da : (answer P r s).length≤L := by dsimp [L,room];omega
  have dy : point.length≤L := by dsimp [L,room];omega
  have single (b : Bool) : [b].take L=[b] := big _ (by change 1≤100*(_+_+_+1);omega)
  have pts (x : ℕ) : (P.val.g1 x).take L=P.val.g1 x := big _ (by rw [plen];dsimp [L,room];omega)
  have masks (j : ℕ) : (Turing.MultiTapeTM.frame (toBits (P.val.q.log2+1) j)).take L=_ :=
    big _ (by rw [length_frame,length_toBits];dsimp [L,room];omega)
  have a₁ := route_run L [1,2,3] [answer P r s,base,marked] (join L)
    (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl (by simp [GGM.length_encodeTuple',L,room] at * <;> omega)
  have one : (route L [1,2,3] (join L)).M.run (input P r s base marked)=PMF.pure (encodeTuple [flag,payload,table,base,marked]) := by
    rw [input,a₁]
    simp (config:={decide:=true}) [join,value_tuple,cat,field,slice,env,port,GlueP.ld,GlueP.updApp,
      big _ da,big _ db,big _ dm]
    simp [answer,BLSCacheMachine.output,flag,payload,table,wire,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have a₂ := route_run L [1,2,3,4,5] [flag,payload,table,base,marked] (request P L)
    (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl (by simp [GGM.length_encodeTuple',L,room] at * <;> omega)
  have two : (route L [1,2,3,4,5] (request P L)).M.run (encodeTuple [flag,payload,table,base,marked])=
      PMF.pure (encodeTuple [regs,flag,table,marked]) := by
    rw [a₂]
    cases r <;> simp (config:={decide:=true}) [request,value_tuple,cat,test,field,slice,lit,env,port,GlueP.ld,GlueP.updApp,
      big _ db,big _ dm,big _ dt,big _ df,big _ dp,flag,payload,entry,regs,CurveRound.registers,v,BLSBoundedSampler.word,
      encodeTuple_cons,encodeTuple_nil,List.append_assoc,single,masks] <;> rfl
  have three := first_run L (CurveScalar.machine P.val.curve P.val.q.log2) regs [flag,table,marked]
    (by simp [GGM.length_encodeTuple',L,room] at * <;> omega)
  rw [(BLSArithmetic.sign_core P v a).2,PMF.pure_map] at three
  have four := route_run L [1,2,3,4] [point,flag,table,marked] (finish L)
    (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl (by simp [GGM.length_encodeTuple',L,room] at * <;> omega)
  rw [stage,followed _ _ _ _ one,followed _ _ _ _ two,followed _ _ _ _ three,four]
  cases r <;> simp (config:={decide:=true}) [finish,value_tuple,test,field,slice,env,port,GlueP.ld,GlueP.updApp,
    big _ dy,big _ dm,big _ dt,big _ df,packet,reply,flag,point,table,v,entry,pts,single]
end Foundations.BonehFranklin.CacheResponse
