import Definitions.Def_Foundations_RSARevealImageTape

/-! # One bounded tape trial for an interactive RSA blinder
Read the modulus and multiplier, draw a candidate directly from fair bits,
reject candidates outside the modulus, exponentiate, multiply, and test
whether the resulting image belongs to the prescribed interval. -/
namespace Foundations.RSABlinderTrial
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DHM SchnorrM SchnorrM.SchnorrImpl NumberKit DLHashM
open DLHashMach (uG uG_inj uG_sc)
abbrev W := List Bool

def left : Fin 11 → Fin 42 := ![16,19,6,5,20,21,22,23,24,25,26]
def right : Fin 11 → Fin 42 := ![16,19,15,3,20,21,22,23,24,25,26]
def prep (w e b : ℕ) : Prog 42 :=
  rd 5 w [false] ⨾ rd 4 w [false] ⨾ .prim (.copy 6 2) ⨾ .prim (.snoc 6 false) ⨾
  emitW 12 (toBits e.size e) ⨾ emitW 3 (toBits (w+1) (b+1)) ⨾ emitW 7 (toBits (w+1) 0)
def core : Prog 42 :=
  map left ltP ⨾ .ifBit 16 (map uG ModArith.powModP ⨾ map right ltP) (.prim (.clear 16))
def finalP : Prog 42 :=
  .prim (.eq 15 7 8) ⨾ .ifBit 8 (.prim (.clear 1)) (.ifBit 16 (.prim (.copy 1 2)) (.prim (.clear 1)))
def preSize (w e : ℕ) := 40*w+e.size+45

theorem shape (w e b : ℕ) : Shape w (prep w e b) core finalP (preSize w e) 10 where
  lf_setup := ⟨lf_rd ..,lf_rd ..,trivial,trivial,lf_emitW ..,lf_emitW ..,lf_emitW ..⟩
  wf_setup := ⟨wf_rd ..,wf_rd ..,trivial,trivial,wf_emitW ..,wf_emitW ..,wf_emitW ..⟩
  cf_setup := cf_seq (cf_rd ..) (cf_seq (cf_rd ..) (cf_seq rfl (cf_seq rfl (cf_seq (cf_emitW ..) (cf_seq (cf_emitW ..) (cf_emitW ..))))))
  ng_core := rfl
  wf_core := ⟨WF.map (by decide : Function.Injective left) SchnorrM.wf_ltP,
    ⟨WF.map uG_inj ModArith.wf_powModP,WF.map (by decide : Function.Injective right) SchnorrM.wf_ltP⟩,trivial⟩
  tbC_core := by simp only [core,tbC,Prog.tbC_map,tbC_ltP,ModArith.tbC_powModP];decide
  tbD_core := by simp only [core,tbD,Prog.tbD_map,tbD_ltP,ModArith.tbD_powModP];decide
  lf_post := ⟨trivial,trivial,trivial,trivial⟩
  wf_post := wf_of_wfB (by decide)
  cf_post := rfl
  pc_pre := by simp [prep,pcount,pcount_rd,pcount_emitW,preSize];omega
  pc_post := by decide

noncomputable def machine (w e b : ℕ) := machB w (prep w e b) core finalP (4*w+2)
def input (w n u : ℕ) := encodeTuple [toBits w n,toBits w u]
def result (e b n u : ℕ) (r : W) :=
  let z:=val r
  let v:=u*z^e%n
  if z<n ∧ 0<v ∧ v≤b then r else []

theorem prepare (w e b n u : ℕ) (r : W) :
    let s:=run (prep w e b) (Function.update (inputStore (0:Fin 42) (input w n u)) 2 r)
    Blank19 s ∧ s 2=r ∧ s 5=toBits w n++[false] ∧ s 4=toBits w u++[false] ∧ s 6=r++[false] ∧
      s 12=toBits e.size e ∧ s 3=toBits (w+1) (b+1) ∧ s 7=toBits (w+1) 0 := by
  dsimp only;simp only [prep,run_seq]
  rw [run_rd (o:=5) (by decide) _ (toBits w n) (encodeTuple [toBits w u]) _ (by simp [input,inputStore,frame_append]) _ (length_toBits ..),
    run_rd (o:=4) (by decide) _ (toBits w u) [] _ (by simp [frame_append,encodeTuple_nil]) _ (length_toBits ..)]
  simp only [run_prim,Prim.apply,run_emitW]
  constructor
  · intro j hj
    have ne (i : Fin 42) (h : i.val<19) : j≠i := by intro eq;subst i;omega
    simp [Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 2 (by decide)),
      Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 4 (by decide)),
      Function.update_of_ne (ne 5 (by decide)),Function.update_of_ne (ne 6 (by decide)),
      Function.update_of_ne (ne 7 (by decide)),Function.update_of_ne (ne 12 (by decide)),inputStore]
  · simp [inputStore]

theorem raw (w e b n u : ℕ) (hn : 1<n) (hw : n<2^w) (hu : u<n) (hb : b<n) (r : W) (hr : r.length=w) :
    let s:=run (prep w e b) (Function.update (inputStore (0:Fin 42) (input w n u)) 2 r)
    run finalP (run core s) 1=result e b n u r := by
  let s:=run (prep w e b) (Function.update (inputStore (0:Fin 42) (input w n u)) 2 r)
  obtain ⟨blank,rr,mm,aa,zz,ee,bound,zero⟩:=prepare w e b n u r
  change Blank19 s at blank
  change s 2=_ at rr
  change s 5=_ at mm
  change s 4=_ at aa
  change s 6=_ at zz
  change s 12=_ at ee
  change s 3=_ at bound
  change s 7=_ at zero
  have vm : val (s 5)=n := by rw [mm,RSATDF.FSI.val_pad1 hw]
  have va : val (s 4)=u := by rw [aa,RSATDF.FSI.val_pad1 (hu.trans hw)]
  have vz : val (s 6)=val r := by rw [zz,show [false]=List.replicate 1 false by rfl,val_append_replicate]
  have ve : val (s 12)=e := by rw [ee,ModArith.toBits_lt_val (Nat.lt_size_self e)]
  have wl : (s 5).length=w+1 := by simp [mm]
  have hl := run_map_ltP (by decide : Function.Injective left) (by decide) (by decide) s blank
    (by change (s 6).length=(s 5).length;simp [zz,mm,hr])
    (by change s 6≠[];simp [zz])
  change run (map left ltP) s=Function.update s 16 [decide (val (s 6)<val (s 5))] at hl
  change run finalP (run core s) 1=_
  rw [core,run_seq,hl,vz,vm,run_ifBit]
  by_cases good : val r<n
  · simp only [good,decide_true,hd,ite_true,run_seq]
    let t:=Function.update s (16:Fin 42) [true]
    have h:=ModArith.run_map_powModP uG_inj t (fun i hi => (blank.update (by decide : (16:Fin 42).val<19) [true]) _ (uG_sc i hi))
      (by change (t 6).length=(t 5).length;simp [t,zz,mm,hr])
      (by change (t 4).length=(t 5).length;simp [t,aa,mm])
      (by change t 5≠[];simp [t,mm])
      (by change val (t 6)<val (t 5);simpa [t,vz,vm] using good)
      (by change val (t 4)<val (t 5);simpa [t,va,vm] using hu)
      (by change 2*val (t 5)≤2^(t 5).length;simp [t,vm,wl,pow_succ];omega)
    let v:=u*(val r)^e%n
    let s':=Function.update t (15:Fin 42) (toBits (w+1) v)
    have hp : run (map uG ModArith.powModP) t=s' := by
      rw [h];change Function.update t 15 (ModArith.powModW (t 5) (t 4) (t 6) (t 12))=_
      simp [ModArith.powModW,t,wl,va,vz,ve,vm,s',v]
    have vb : v<2^(w+1) := by have := Nat.mod_lt (u*(val r)^e) (by omega : 0<n);dsimp [v];rw [pow_succ];omega
    have bb : b+1<2^(w+1) := by rw [pow_succ];omega
    have hc:=run_map_ltP (by decide : Function.Injective right) (by decide) (by decide) s'
      ((blank.update (by decide : (16:Fin 42).val<19) [true]).update (by decide : (15:Fin 42).val<19) _)
      (by change (s' 15).length=(s' 3).length;simp [s',t,bound])
      (by change s' 15≠[];intro eq;have := congrArg List.length eq;simp [s'] at this)
    change run (map right ltP) s'=Function.update s' 16 [decide (val (s' 15)<val (s' 3))] at hc
    change run finalP (run (map right ltP) (run (map uG ModArith.powModP) t)) 1=_
    rw [hp,hc]
    have nonzero : toBits (w+1) v=toBits (w+1) 0 ↔ v=0 :=
      RSATDF.FSI.toBits_inj' vb (by positivity)
    change run finalP _ 1=(if val r<n ∧ 0<v ∧ v≤b then r else [])
    by_cases hz : v=0 <;> by_cases hv : v≤b <;>
      simp [finalP,run_seq,run_prim,Prim.apply,run_ifBit,s',t,bound,zero,rr,hd,
        Function.update,ModArith.toBits_lt_val vb,ModArith.toBits_lt_val bb,nonzero,good,hz,hv,
        Nat.pos_iff_ne_zero,Nat.lt_succ_iff]
  · by_cases eq : s 15=s 7 <;> simp [eq,good,hd,finalP,run_seq,run_prim,Prim.apply,run_ifBit,result,Function.update]

theorem law (w e b n u : ℕ) (hn : 1<n) (hw : n<2^w) (hu : u<n) (hb : b<n) :
    (machine w e b).run (input w n u)=(uniformWord w).map (result e b n u) := by
  rw [machine,run_machB (shape ..),List.take_of_length_le (by simp [input,encodeTuple_cons,encodeTuple_nil];omega)]
  apply Cslib.Probability.PMF.map_congr_on_support
  intro r hr;exact raw _ _ _ _ _ hn hw hu hb r (BitString.length_of_mem_support_uniformList hr)

theorem cost (w e b : ℕ) : (machine w e b).cost≤(8018*400^4+1038*3^42*80000^2)*(w+e.size+1)^4 := by
  let X:=w+e.size+1
  have cs : core.size≤62000 := by simp [core,Prog.size,Prog.size_map,size_ltP,(ModArith.bounds_powModP 0).2.2]; decide
  have h:=mach_cost_le (shape w e b) cs (4*w+2) (400*X) (80000*X)
    (by dsimp [preSize,X];omega) (by dsimp [preSize,X];omega)
  have sq : X^2≤X^4 := Nat.pow_le_pow_right (by dsimp [X];omega) (by decide)
  unfold machine Machine.cost;apply h.trans
  rw [mul_pow,mul_pow,add_mul];dsimp only [X] at *;nlinarith
end Foundations.RSABlinderTrial
