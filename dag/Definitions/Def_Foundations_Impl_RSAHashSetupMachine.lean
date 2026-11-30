import Definitions.Def_Foundations_Impl_RSAHashUnitMachine
import Definitions.Def_Foundations_Impl_RSAHashReduction
import Definitions.Def_Foundations_Impl_NaorMachines
import Definitions.Def_Foundations_RSATDF_MRProg
import Definitions.Def_Foundations_RSATDF_GenSpec

/-! # RSA hash setup on fair coins
The prime generator's private output stays inside the composition. A formatter
retains only its public modulus, and a second machine samples a unit modulo that
modulus. The sole output frame contains the public modulus and the public unit. -/

namespace Foundations.RSAHashSetupMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSATDF RSATDF.MachCommon RSATDF.Gen NumberKit DHM RSAHashBridge RSAHashReduction

noncomputable def cfg (rp : RSA.Params) (bases : Finset ℕ) : Cfg :=
  ⟨47,MRProg.primeProg rp.primeBits bases.toList,MRProg.reg MRProg.rIN,MRProg.reg MRProg.rRES,
    47,InvModP.invProg (dWidth rp),MRProg.reg InvModP.iA,MRProg.reg InvModP.iN,
    MRProg.reg InvModP.iFLAG,MRProg.reg InvModP.iOUT⟩

theorem cfg_spec (rp : RSA.Params) (bases : Finset ℕ) (hb : MRBasesNZ rp.primeBits bases)
    (hlt : ∀ b∈bases,b<2^(2*rp.primeBits)) :
    (cfg rp bases).Spec rp.primeBits (dWidth rp) :=
  ⟨MRProg.wf_primeProg _ _,MRProg.coinFree_primeProg _ _,InvModP.wf_invProg _,
    InvModP.coinFree_invProg _,fun m hm => MRProg.run_primeProg _ _ bases hb hlt hm,
    fun a n ha hn h1 => InvModP.run_invProg _ _ _ ha hn h1⟩

def dupP (w : ℕ) : Prog 9 := cp 2 0 ⨾ moveN 1 0 (2*w+1) ⨾ moveN 1 2 (2*w+1)

def joinP (w : ℕ) : Prog 9 := unframeN 2 0 w ⨾ moveN 1 0 (2*w) ⨾ frameMoveN 1 2 w ⨾ .prim (.snoc 1 false)

noncomputable def dup (w : ℕ) := (XProg.prog (dupP w)).toMachineB 0 1 (2*w)
noncomputable def join (w : ℕ) := (XProg.prog (joinP w)).toMachineB 0 1 (4*w+2)

private theorem xrun {p : Prog 9} (w : ℕ) (hwf : p.WF) (hcf : p.CoinFree) (x : List Bool) :
    ((XProg.prog p).toMachineB 0 1 w).run x = PMF.pure (run p (inputStore 0 (x.take (w+1))) 1) := by
  rw [XProg.run_toMachineB (.prog p) hwf,XProg.law_eq_run_flat_cf (.prog p) hcf,PMF.pure_map]
  rfl

theorem dup_run (w : ℕ) (n sk : List Bool) (hn : n.length=w) :
    (dup w).run (encodeTuple [n,sk]) = PMF.pure (encodeTuple [n,n]) := by
  have hf : (MultiTapeTM.frame n).length=2*w+1 := by simp [hn]
  have ht : (encodeTuple [n,sk]).take (2*w+1)=MultiTapeTM.frame n := by
    rw [encodeTuple_cons,←hf,List.take_left]
  have hcf : (dupP w).CoinFree := by
    simp only [dupP,cp,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true]
    exact ⟨trivial,coinFree_moveN _ _ _,coinFree_moveN _ _ _⟩
  rw [dup,xrun _ (show (dupP w).WF from ⟨trivial,wf_moveN _ _ _,wf_moveN _ _ _⟩) hcf,ht]
  simp [dupP,run_seq,run_copy,run_moveN (by decide : (1:Fin 9)≠0),run_moveN (by decide : (1:Fin 9)≠2),
    inputStore,List.take_of_length_le hf.le,Prog.encodeTuple_cons,Prog.encodeTuple_nil]

theorem join_run (w : ℕ) (y n : List Bool) (hy : y.length=w) (hn : n.length=w) :
    (join w).run (encodeTuple [y,n]) = PMF.pure (encodeTuple [n++y]) := by
  have ht : (encodeTuple [y,n]).length≤4*w+2+1 := by simp [encodeTuple_cons,encodeTuple_nil,hy,hn]; omega
  have hcf : (joinP w).CoinFree := by
    simp only [joinP,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true]
    exact ⟨cf_unframeN _ _ _,coinFree_moveN _ _ _,coinFree_frameMoveN _ _ _,trivial⟩
  rw [join,xrun _ (show (joinP w).WF from ⟨wf_unframeN _ _ _,wf_moveN _ _ _,wf_frameMoveN _ _ _,trivial⟩)
    hcf,List.take_of_length_le ht]
  simp only [joinP,run_seq]
  rw [←hy,run_unframeN (by decide : (2:Fin 9)≠0) y (encodeTuple [n]) _ (by simp [inputStore,encodeTuple_cons]),
    run_moveN (by decide : (1:Fin 9)≠0),run_frameMoveN (by decide : (1:Fin 9)≠2) _ _ (by simp [inputStore])]
  have nf : 2*y.length = (frameBody n).length := by simp [DLHashMach.length_frameBody,hy,hn]
  simp [run_prim,Prim.apply,inputStore,encodeTuple_cons,encodeTuple_nil,frame_eq,frameBody,
    ← frame_eq,RSATDF.FSI.frame_append_eq] at *
  all_goals simp_all [frameBody,frame_eq,DLHashMach.length_frameBody,List.append_assoc]

noncomputable def machine (rp : RSA.Params) (bases : Finset ℕ) (T : ℕ) (fb : ℕ × ℕ) : Machine :=
  let W := 2*rp.primeBits
  ((cfg rp bases).mach rp.primeBits (dWidth rp) T (toBits (dWidth rp) rp.e) fb).andThenLin
    (Carry.carry (dup W) (RSAHashUnitMachine.machine W T) (join W) (4*W+2))

theorem law (rp : RSA.Params) (bases : Finset ℕ) (T : ℕ) (fb : ℕ × ℕ)
    (hb : MRBasesNZ rp.primeBits bases) (hlt : ∀ b∈bases,b<2^(2*rp.primeBits))
    (ha : RSA.Admissible rp) (hfb : fb∈RSA.primePairs rp.primeBits rp.e) (x : List Bool) :
    (machine rp bases T fb).run x = (publicSampler rp T fb).map (fun z => encodeTuple [key rp z.1 z.2]) := by
  let W := 2*rp.primeBits
  rw [machine,Machine.run_andThenLin,(cfg rp bases).run_mach rp T fb ha (cfg_spec rp bases hb hlt) hfb x,
    PMF.bind_map,publicSampler,PMF.map_bind]
  apply MachAssembly.bind_congr_support
  intro pq h
  have hmem := MachAssembly.pairSampler_support rp T fb hfb pq h
  obtain ⟨hp,hq,hd,-,hnW⟩ := MachAssembly.primePairs_facts hmem
  let n := modOf pq
  have hn : 1<n := by dsimp [n,modOf]; nlinarith [hp.two_le,hq.two_le]
  let pk := RSA.natWord W n
  let sk := skWord rp n ((cfg rp bases).dOf (dWidth rp) rp.e pq)
  have hpk : pk.length=W := by simp [pk,RSA.natWord]
  change (Carry.carry (dup W) (RSAHashUnitMachine.machine W T) (join W) (4*W+2)).run (encodeTuple [pk,sk]) = _
  rw [Carry.run_carry_tuple (dup W) _ _ _ _ pk [pk] (dup_run W pk sk hpk)
    (by simp [encodeTuple_cons,encodeTuple_nil,hpk]; omega)]
  have pw : pk=toBits W n := MachCommon.natWord_eq_toBits _ _
  rw [pw,RSAHashUnitMachine.run_machine _ _ _ hn hnW,PMF.bind_map,PMF.map_comp]
  simp only [Function.comp_def]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext y
  exact join_run W (toBits W y) (toBits W n) (length_toBits _ _) (length_toBits _ _)

end Foundations.RSAHashSetupMachine
