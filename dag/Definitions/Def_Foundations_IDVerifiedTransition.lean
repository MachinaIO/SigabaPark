import Definitions.Def_Foundations_IDCheckedRegisters
/-! # End-to-end native continuation, including verification and state installation -/
namespace Foundations.IDVerifiedTransition
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit IDCheckedRegisters MerkleBounds
open IDNormalSlot (Slot)
open GlueP GGMHM
open SigabaNeo.Tape.Prog (encodeTuple_cons encodeTuple_nil)
noncomputable def zWire : Wire input := (qWire.atField 1).atField 1
def response (d : W) := nth 1 (nth 1 d)
noncomputable def args : Wire input :=
  tupleW [param input (fun i => ID.paramsWord i.p) (linear (by intro i;unfold size;omega)),
    keyWire,row.atField 1,fill (row.atField 2),zWire]
theorem args_val (i : Arg) (v : Data i) : args.value i v=
    encodeTuple [ID.paramsWord i.p,v.vk,commitment (chosen i v),List.ofFn (challenge (stored (chosen i v))),response v.q] := by
  obtain ⟨hq,hk,_,_⟩ := fields i v
  have r := row_value i v
  have t : (row.atField 1).value i v=commitment (chosen i v) := by
    rw [value_at,r];cases chosen i v <;> simp [IDRequestRoute.slot,commitment,nth_tuple,List.getD] <;> rfl
  have c : (row.atField 2).value i v=inWord (stored (chosen i v)) := by
    rw [value_at,r];cases chosen i v <;> simp [IDRequestRoute.slot,stored,inWord,nth_tuple,List.getD] <;> rfl
  have z : zWire.value i v=response v.q := by simp only [zWire,response,value_at,hq]
  simp only [args,tuple_value,List.map_cons,List.map_nil,param,hk,t,fillC _ i v _ c,z]
open Classical in
noncomputable def hit (i : Arg) (v : Data i) := decide (v.good (commitment (chosen i v))
  (List.ofFn (challenge (stored (chosen i v)))) (response v.q))
abbrev config (i : Arg) (N : ℕ) : IDResponseCheck.Arg := ⟨i.p,i.I,i.h,N⟩
noncomputable def flag : Wire input :=
  args.feed (fun i => ⟨(IDResponseCheck.test.gate (config i (args.gate i).bound)).M,_,le_rfl⟩)
    (fun i v => [hit i v]) (by
      intro i v
      have e := args_val i v
      have enough := args.fits i v
      rw [e] at enough ⊢
      let s : IDResponseCheck.Data (config i (args.gate i).bound) :=
        ⟨v.vk,commitment (chosen i v),challenge (stored (chosen i v)),response v.q,v.keep,v.good,v.laws,enough⟩
      have hw := IDResponseCheck.execution _ s
      dsimp only [s,config,IDResponseCheck.inp] at hw
      by_cases ok : v.good (commitment (chosen i v)) (List.ofFn (challenge (stored (chosen i v)))) (response v.q) <;> simpa only [config,hit,ok,if_pos,if_neg,decide_true,decide_false,ite_true,ite_false] using hw) (by
      obtain ⟨K,d,F⟩ := IDResponseCheck.uniform
      have h : Poly size (fun i => IDResponseCheck.size (config i (args.gate i).bound)) := by
        have pc : Poly size (fun i => (ID.paramsWord i.p).length) := linear (by intro i;unfold size;omega)
        have hc : Poly size Arg.h := linear (by intro i;unfold size;omega)
        have a : Poly size (fun i => (i.I.machine ID.Alg.verify1).cost) := linear (by intro i;unfold size;omega)
        have b : Poly size (fun i => (i.I.machine ID.Alg.verify2).cost) := linear (by intro i;unfold size;omega)
        exact ((((args.cost.add hc).add pc).add a).add b)
      exact ((const K).mul ((h.add (const 1)).pow d)).of_le fun i => F _)
theorem valid (i : Arg) (v : Data i) : IDResumeLaw.ValidBit v.good v.s.1.1.2 v.q (hit i v) := by
  classical
  intro j m t c z req st finish
  have msg := (IDMarkedDispatch.read_iff ..).mp req
  have fz : m=encodeTuple [[],z] := by
    simpa [encodeTuple_cons,encodeTuple_nil,frame] using (SchnorrID.SimN.finZ_eq_some_iff m z).mp finish
  have selected : chosen i v=.pending t c := by simp [chosen,IDCheckedRegisters.read,req,st]
  have zz : response v.q=z := by rw [response,msg,nth_tuple];change nth 1 m=z;rw [fz,nth_tuple];rfl
  unfold hit
  rw [selected,zz]
  exact decide_eq_true_iff
noncomputable def sourceWire : Wire input := tupleW [qWire,stateWire,fill recvWire,flag]
theorem src (i : Arg) (v : Data i) :
    sourceWire.value i v=IDResumeRegisters.packet v.q v.s (challenge v.recv) (hit i v) := by
  obtain ⟨q,_,s,c⟩ := fields i v
  have f : flag.value i v=[hit i v] := rfl
  simp only [sourceWire,tuple_value,List.map_cons,List.map_nil,q,s,fillC _ i v _ c,f,IDResumeRegisters.packet]
noncomputable def body (ch : Fin 4) : Wire input :=
  sourceWire.feed (fun i => (IDResumeCircuit.post ch).gate ⟨(sourceWire.gate i).bound,i.r⟩)
    (fun i v => let a := IDSessionResume.next v.good ch v.q v.s (challenge v.recv)
                encodeTuple [a.1,IDResumeRegisters.word a.2]) (by
      intro i v
      have cap := sourceWire.fits i v
      rw [src] at cap ⊢
      exact IDResumeExecution.execution ⟨_,i.r⟩ ch v.q v.s (challenge v.recv) v.good (hit i v) (valid i v) cap) (by
      obtain ⟨K,d,F⟩ := (IDResumeCircuit.post ch).cost
      exact ((const K).mul (((sourceWire.cost.add pr).add (const 1)).pow d)).of_le fun i => F ⟨_,i.r⟩)
noncomputable def install (ch : Fin 4) : Wire input :=
  let a := body ch
  (a.atField 0).pair (keyWire.pair (a.atField 1))
theorem execution (i : Arg) (ch : Fin 4) (v : Data i) :
    ((install ch).gate i).M.run (input.word i v)=PMF.pure
      (let a := IDSessionResume.next v.good ch v.q v.s (challenge v.recv);encodeTuple [a.1,store v.vk a.2]) := by
  apply ((install ch).run i v).trans
  apply congrArg PMF.pure
  let a := IDSessionResume.next v.good ch v.q v.s (challenge v.recv)
  have b : (body ch).value i v=encodeTuple [a.1,IDResumeRegisters.word a.2] := rfl
  change encodeTuple [((body ch).atField 0).value i v,encodeTuple [keyWire.value i v,((body ch).atField 1).value i v]]=_
  rw [value_at,value_at,b,(fields i v).2.1,nth_tuple,nth_tuple];rfl
end Foundations.IDVerifiedTransition
