import Definitions.Def_Foundations_ParallelOffsetTape
import Definitions.Def_Foundations_ModuloChallenge
import Definitions.Def_Foundations_RSATDF_GenFinCost

/-! # Serialized PMAC0 position-mask evaluator with a uniform machine budget -/
namespace Foundations.ParallelOffsetMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ModArith Cslib Turing
abbrev W := List Bool
def setup (w p k : ℕ) : Prog 34 :=
  NumberKit.moveN 1 0 w ⨾ .prim (.copy 20 0) ⨾ putW 2 (toBits w k) ⨾ putW 3 (toBits w p)
def port (i : Fin 21) : Fin 34 := ⟨i.val,by omega⟩
def core := Prog.map port ParallelOffsetTape.program
def post : Prog 34 := .prim (.copy 1 1)
def pre (w : ℕ) := 4*w+5
noncomputable def machine (w p k : ℕ) := DHM.mach 0 (setup w p k) core post (2*w) (pre w) 1

theorem shape (w p k : ℕ) : DHM.Shape 0 (setup w p k) core post (pre w) 1 where
  lf_setup := ⟨RSATDF.Gen.lf_moveN' ..,trivial,loopFree_putW ..,loopFree_putW ..⟩
  cf_setup := by
    have a := NumberKit.coinFree_moveN (1:Fin 34) 0 w
    have b := coinFree_putW (2:Fin 34) (toBits w k)
    have c := coinFree_putW (3:Fin 34) (toBits w p)
    simp only [setup,CoinFree,coinFreeB,Bool.and_eq_true] at *
    exact ⟨a,trivial,b,c⟩
  wf_setup := ⟨NumberKit.wf_moveN ..,trivial,wf_putW ..,wf_putW ..⟩
  ng_core := rfl
  wf_core := WF.map (by decide) ⟨WF.map (by decide) wf_mulModP,WF.map (by decide) wf_addModP⟩
  tbC_core := by simp only [core,ParallelOffsetTape.program,Prog.tbC_map,tbC,tbC_mulModP];decide
  tbD_core := by simp only [core,ParallelOffsetTape.program,Prog.tbD_map,tbD,tbD_mulModP];decide
  lf_post := trivial
  cf_post := rfl
  wf_post := trivial
  pc_pre := by simp [setup,pcount,RSATDF.Gen.pcount_moveN',pre,length_toBits];omega
  pc_post := by decide

def budget (w : ℕ) := DHM.clockOf (2*w) (pre w) 1 + 846*3^34*(60*pre w+12445+64)^2
theorem cost (w p k : ℕ) : (machine w p k).cost ≤ budget w := by
  rw [machine,DHM.cost_mach]
  apply Nat.add_le_add_left
  apply DHM.descLen_le
  have h := DHM.size_le_of_loopFree (p := DHM.coinsP 2 11 0 ⨾ setup w p k)
    ⟨DHM.lf_coinsP ..,(shape w p k).lf_setup⟩
  have hc := (shape w p k).pc_pre
  simp only [pcount,DHM.pcount_coinsP] at h
  simp only [DHM.mprog,size,post,Prim.pad,core,size_map,(ParallelOffsetTape.bounds 0).2]
  simp only [size] at h
  omega

theorem law (w p k : ℕ) (i x : W) (hi : i.length=w) (hx : x.length=w) (hw : 0<w)
    (room : 2*p≤2^w) (bound : p<2^w) (key : k<p) (pos : val i<p) (msg : val x<p) :
    (machine w p k).run (i++x)=PMF.pure (toBits w ((val x+val i*k)%p)) := by
  let s := Function.update (inputStore (0:Fin 34) (i++x)) 2 ([] : W)
  let v := (setup w p k).run s
  let z := v ∘ port
  have at0 : z 1=i ∧ z 2=toBits w k ∧ z 3=toBits w p ∧ z 20=x := by
    simp [z,v,setup,s,port,run_seq,NumberKit.run_moveN (by decide : (1:Fin 34)≠0),run_prim,Prim.apply,
      run_putW,inputStore,List.take_left' hi,List.drop_left' hi,Function.comp_def]
  obtain ⟨zi,zk,zp,zx⟩ := at0
  have cl (j : Fin 21) (lo : 4 ≤ j.val) (up : j.val<20) : z j=[] := by
    have ne (a : Fin 34) (h : a.val<4 ∨ 20≤a.val) : port j≠a := by intro eq;have := congrArg Fin.val eq;change j.val=a.val at this;omega
    simp [z,v,s,setup,run_seq,NumberKit.run_moveN (by decide : (1:Fin 34)≠0),run_prim,Prim.apply,run_putW,
      Function.comp_def,Function.update_of_ne,ne _ (by decide : (3:Fin 34).val<4 ∨ 20≤_),ne _ (by decide : (2:Fin 34).val<4 ∨ 20≤_),
      ne _ (by decide : (20:Fin 34).val<4 ∨ 20≤_),ne _ (by decide : (1:Fin 34).val<4 ∨ 20≤_),
      ne _ (by decide : (0:Fin 34).val<4 ∨ 20≤_),inputStore]
  have pv := toBits_lt_val bound
  have kv := toBits_lt_val (key.trans bound)
  have h := ParallelOffsetTape.run z cl (by simp [zi,zp,hi,length_toBits]) (by simp [zx,zp,hx,length_toBits])
    (by intro e;rw [zp] at e;have := congrArg List.length e;simp [length_toBits] at this;omega)
    (by simpa [zi,zp,pv] using pos) (by simpa [zx,zp,pv] using msg) (by simpa [zp,pv,length_toBits] using room)
  rw [machine,DHM.run_mach (shape w p k) _ (by simp [hi,hx];omega),BitString.uniformList_zero,PMF.pure_map]
  apply congrArg PMF.pure
  change (map port ParallelOffsetTape.program).run v (port 1)=_
  rw [run_map (show Function.Injective port by decide), (show Function.Injective port by decide).extend_apply]
  simpa only [z,zi,zx,zp,zk,pv,kv,length_toBits] using h
end Foundations.ParallelOffsetMachine
