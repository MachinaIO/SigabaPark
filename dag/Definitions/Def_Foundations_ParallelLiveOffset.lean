import Definitions.Def_Foundations_ParallelOffsetCompiler

/-! Evaluate the masked inner address with the binary multiplier supplied on the input tape. -/
namespace Foundations.ParallelLiveOffset
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ModArith
open ParallelOffsetMachine (W core post port)
def setup (w p : ℕ) : Prog 34 :=
  NumberKit.moveN 1 0 w ⨾ NumberKit.moveN 20 0 w ⨾ .prim (.copy 2 0) ⨾ putW 3 (toBits w p)
def pre (w : ℕ) := 7*w+8
theorem shape (w p : ℕ) : DHM.Shape 0 (setup w p) core post (pre w) 1 where
  lf_setup := ⟨RSATDF.Gen.lf_moveN' ..,RSATDF.Gen.lf_moveN' ..,trivial,loopFree_putW ..⟩
  cf_setup := by
    have h := NumberKit.coinFree_moveN (1:Fin 34) 0 w
    have j := NumberKit.coinFree_moveN (20:Fin 34) 0 w
    have k := coinFree_putW (3:Fin 34) (toBits w p)
    simp only [setup,CoinFree,coinFreeB,Bool.and_eq_true] at *
    exact ⟨h,j,trivial,k⟩
  wf_setup := ⟨NumberKit.wf_moveN ..,NumberKit.wf_moveN ..,trivial,wf_putW ..⟩
  ng_core := (ParallelOffsetMachine.shape w p 0).ng_core
  wf_core := (ParallelOffsetMachine.shape w p 0).wf_core
  tbC_core := (ParallelOffsetMachine.shape w p 0).tbC_core
  tbD_core := (ParallelOffsetMachine.shape w p 0).tbD_core
  lf_post := trivial
  cf_post := rfl
  wf_post := trivial
  pc_pre := by simp [setup,pcount,RSATDF.Gen.pcount_moveN',pre,length_toBits];omega
  pc_post := by decide

noncomputable def machine (w p N : ℕ) := DHM.mach 0 (setup w p) core post N (pre w) 1
def start (u : W) := Function.update (inputStore (0:Fin 34) u) 2 ([] : W)
def code (w p : ℕ) (u : W) := post.run (core.run ((setup w p).run (start u))) 1
theorem eval (w p N : ℕ) (u : W) (hu : u.length≤N) : (machine w p N).run u=PMF.pure (code w p u) := by
  rw [machine,DHM.run_mach (shape w p) u hu,BitString.uniformList_zero,PMF.pure_map]
  rfl

theorem canonical (w p : ℕ) (i x k : W) (hi : i.length=w) (hx : x.length=w) (hw : 0<w)
    (room : 2*p≤2^w) (bound : p<2^w) (pos : val i<p) (msg : val x<p) :
    code w p (i++x++k)=toBits w ((val x+val i*val k)%p) := by
  let v := (setup w p).run (start (i++x++k))
  let z := v ∘ port
  have at0 : z 1=i ∧ z 2=k ∧ z 3=toBits w p ∧ z 20=x := by
    simp [z,v,start,setup,port,run_seq,NumberKit.run_moveN (by decide : (1:Fin 34)≠0),
      NumberKit.run_moveN (by decide : (20:Fin 34)≠0),run_prim,Prim.apply,run_putW,inputStore,
      List.append_assoc,List.take_left' hi,List.drop_left' hi,List.take_left' hx,List.drop_left' hx,Function.comp_def]
  obtain ⟨zi,zk,zp,zx⟩ := at0
  have cl (j : Fin 21) (lo : 4≤j.val) (up : j.val<20) : z j=[] := by
    have ne (a : Fin 34) (h : a.val<4 ∨ 20≤a.val) : port j≠a := by intro eq;have := congrArg Fin.val eq;change j.val=a.val at this;omega
    simp [z,v,start,setup,run_seq,NumberKit.run_moveN (by decide : (1:Fin 34)≠0),
      NumberKit.run_moveN (by decide : (20:Fin 34)≠0),run_prim,Prim.apply,run_putW,Function.comp_def,
      Function.update_of_ne,ne _ (by decide : (3:Fin 34).val<4 ∨ 20≤_),ne _ (by decide : (2:Fin 34).val<4 ∨ 20≤_),
      ne _ (by decide : (20:Fin 34).val<4 ∨ 20≤_),ne _ (by decide : (1:Fin 34).val<4 ∨ 20≤_),
      ne _ (by decide : (0:Fin 34).val<4 ∨ 20≤_),inputStore]
  have pv := toBits_lt_val bound
  have h := ParallelOffsetTape.run z cl (by simp [zi,zp,hi,length_toBits]) (by simp [zx,zp,hx,length_toBits])
    (by intro e;rw [zp] at e;have := congrArg List.length e;simp [length_toBits] at this;omega)
    (by simpa [zi,zp,pv] using pos) (by simpa [zx,zp,pv] using msg) (by simpa [zp,pv,length_toBits] using room)
  change (map port ParallelOffsetTape.program).run v (port 1)=_
  rw [run_map (show Function.Injective port by decide), (show Function.Injective port by decide).extend_apply]
  simpa only [z,zi,zx,zp,zk,pv,length_toBits] using h
end Foundations.ParallelLiveOffset
