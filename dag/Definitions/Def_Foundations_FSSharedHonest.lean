import Definitions.Def_Foundations_FSSharedHonestRoutes
import Definitions.Def_Foundations_FSSharedDispatcher
import Definitions.Def_Foundations_FSHonestProofPort
import Definitions.Def_Foundations_ROMHashImpl

/-! Honest Fiat–Shamir proof generation with the complete hash table, transcripts
and private commitment state on tape. The closed handler makes no oracle calls. -/
namespace Foundations.FSSharedHonest
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming
open SigabaNeo.Tape.Prog Cascade.PacketRoute Cascade.PacketChain ShamirRoot
open FSSharedRoutes FSSharedHonestRoutes FSSharedDispatcher FSHonestProofPort
private theorem appendPacket (a b c : Word) : encodeTuple [a,b]++encodeTuple [c]=encodeTuple [a,b,c] := by
  simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
private theorem appendHash (c : Word) (s : ROM.State) (v : Word) :
    FSLoggedHashPort.packet c s++encodeTuple [v]=encodeTuple [c,FSCacheTape.wire s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog,v] := by
  simp [FSLoggedHashPort.packet,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
noncomputable def finish (Z : Machine) (n B : ℕ) := chain (expand B) fun b =>
  chain (responseArgs b) fun d => first d (box (post Z (room n)))
noncomputable def middle (Z : Machine) (h : ROM.Params) (m n B : ℕ) := chain (expand B) fun b =>
  chain (addressArgs b) fun d => chain (first d (FSLoggedHashPort.machine false h m (d+h.outLen))) (finish Z n)
noncomputable def machine (C Z : Machine) (h : ROM.Params) (m n B : ℕ) :=
  chain (first B (box (pre C (room n)))) (middle Z h m n)

private theorem finish_run (Z : Machine) (n B : ℕ) (pw x y st t c : Word) (s : ROM.State)
    (hz : Z.time≤n) (hp : pw.length≤n) (hx : x.length≤n) (hy : y.length≤n)
    (hs : st.length≤n) (ht : t.length≤n) (hc : c.length≤n)
    (fit : (encodeTuple [FSLoggedHashPort.packet c s,saved pw x y st t]).length≤B) :
    (finish Z n B).M.run (encodeTuple [FSLoggedHashPort.packet c s,saved pw x y st t])=
    (Z.run (encodeTuple [pw,x,y,st,c])).map (fun raw => encodeTuple [encodeTuple [t,second raw],state s]) := by
  apply pure_chain _ _ _ _ (expand_run _ _ _ fit)
  intro f
  rw [appendHash] at f ⊢
  apply pure_chain _ _ _ _ (responseArgs_run _ _ _ _ _ _ f)
  intro f
  change (first _ (box (post Z (room n)))).M.run (encodeTuple [encodeTuple [c,saved pw x y st t],state s])=_
  rw [first_run _ _ _ [state s] f]
  rw [show (box (post Z (room n))).M.run _=_ from post_law Z n _ _ _ _ _ _ hz hp hx hy hs ht hc,PMF.map_comp]
  rfl

private theorem smallRead (raw : Word) :
    (OPRFOneMorePairResult.read raw).1.length≤raw.length ∧ (OPRFOneMorePairResult.read raw).2.length≤raw.length := by
  unfold OPRFOneMorePairResult.read
  cases e : decodeArgs 2 raw with
  | none => simp
  | some l =>
    obtain ⟨hl,ew⟩ := EtM.decodeArgs_some e
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    subst raw;simp [encodeTuple_cons,encodeTuple_nil] <;> omega

private theorem hash_width (h : ROM.Params) (n : ℕ) (a : Word) (s : ROM.State)
    (hh : h.outLen≤n) (sz : ROMHashImpl.Sized h s) (r : Word × ROM.State) (hr : r∈(ROM.hash h false a s).support) : r.1.length≤n := by
  by_cases ok : a.length≤h.maxInput
  · exact (ROMHashImpl.reply_size h false a s ok sz r hr).1.le.trans hh
  · simp [ROM.hash,ok] at hr;rw [hr];simp

private theorem middle_run (Z : Machine) (h : ROM.Params) (m n B : ℕ) (pw x y st t : Word) (s : ROM.State)
    (hz : Z.time≤n) (hp : pw.length≤n) (hx : x.length≤n) (hy : y.length≤n)
    (hs : st.length≤n) (ht : t.length≤n) (hh : h.outLen≤n) (sz : ROMHashImpl.Sized h s) (rows : s.table.length≤m)
    (fit : (encodeTuple [encodeTuple [coordinate y t,saved pw x y st t],state s]).length≤B) :
    (middle Z h m n B).M.run (encodeTuple [encodeTuple [coordinate y t,saved pw x y st t],state s]) =
      (ROM.hash h false (coordinate y t) s).bind fun r => (Z.run (encodeTuple [pw,x,y,st,r.1])).map
      (fun raw => encodeTuple [encodeTuple [t,second raw],state r.2]) := by
  apply pure_chain _ _ _ _ (expand_run _ _ _ fit)
  intro f
  rw [appendPacket] at f ⊢
  apply pure_chain _ _ _ _ (addressArgs_run _ _ _ _ f)
  intro f
  rw [←flat] at f ⊢
  let B' := (addressArgs (expand B).bound).bound
  let a := coordinate y t
  let v := saved pw x y st t
  let H := FSLoggedHashPort.machine false h m (B'+h.outLen)
  have hh' := FSLoggedHashPort.apply_hash false h m (B'+h.outLen) a s
    (le_trans ((field_len _ _ (List.Mem.head _)).trans f) (Nat.le_add_right ..)) rows (Nat.le_add_left ..)
  have wire : (first B' H).M.run (encodeTuple [FSLoggedHashPort.packet a s,v])=(ROM.hash h false a s).map
      (fun r => encodeTuple [FSLoggedHashPort.packet r.1 r.2,v]) := by
    rw [first_run _ _ _ [v] f,show H.M.run _=_ from hh',PMF.map_comp];rfl
  apply map_chain _ _ _ _ _ wire
  intro r hr cap
  exact finish_run Z n _ pw x y st t r.1 r.2 hz hp hx hy hs ht (hash_width h n a s hh sz r hr) cap

theorem law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (m n B : ℕ) (x : R.X) (y : R.Y) (s : ROM.State) (cm : (I.machine Alg.commit).time≤n)
    (rs : (I.machine Alg.respond).time≤n) (hp : (SigmaProtocol.paramsWord R p).length≤n)
    (hx : (R.encX x).length≤n) (hy : (R.encY y).length≤n) (hh : h.outLen≤n)
    (sz : ROMHashImpl.Sized h s) (rows : s.table.length≤m)
    (fit : (encodeTuple [encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y),state s]).length≤B) :
    (machine (I.machine Alg.commit) (I.machine Alg.respond) h m n B).M.run
      (encodeTuple [encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y),state s])=
      (FiatShamirROMProgramming.real p I h x y s (R.encY y)).map view := by
  let C := I.machine Alg.commit
  let Z := I.machine Alg.respond
  let pw := SigmaProtocol.paramsWord R p
  let w := encoded pw (R.encX x) (R.encY y)
  let rd := OPRFOneMorePairResult.read
  let msg := fun raw => encodeTuple [coordinate (R.encY y) (rd raw).1,saved pw (R.encX x) (R.encY y) (rd raw).2 (rd raw).1]
  have prepLaw := pre_law C n pw (R.encX x) (R.encY y) cm hp hx hy
  have wire : (first B (box (pre C (room n)))).M.run (encodeTuple [w,state s]) =
      (C.run w).map (fun raw => encodeTuple [msg raw,state s]) := by
    rw [first_run _ _ _ [state s] fit,show (box (pre C (room n))).M.run w=_ from prepLaw,PMF.map_comp];rfl
  have cp : commit p I x y=(C.run w).map rd := by
    simp only [commit,out2,SigabaNeo.Impl.run,PMF.map_comp,Function.comp_def]
    exact congrArg (fun f => PMF.map f _) (funext (fun a => (read_two a).symm))
  rw [FiatShamirROMProgramming.real,cp,PMF.map_bind,PMF.bind_map]
  apply map_chain _ _ _ _ _ wire
  intro raw hr bound
  have l := (MLoop.length_le_time_of_mem_run _ _ _ hr).trans cm
  have lr := smallRead raw
  simp only [Function.comp_apply]
  rw [middle_run Z h m n _ pw _ _ _ _ s rs hp hx hy (lr.2.trans l) (lr.1.trans l) hh sz rows bound,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext r
  simp only [respond,out1,SigabaNeo.Impl.run,PMF.map_comp,Function.comp_def,second,view]
  rfl

end Foundations.FSSharedHonest
