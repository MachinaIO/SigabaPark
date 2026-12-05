import Definitions.Def_Foundations_Impl_RSAHashWords
import Definitions.Def_Foundations_RSARevealFairTape

/-! # RSA reveal image calculation with the runtime multiplier
The register holding the accumulator starts at the public challenge for a
marked slot and at one for an ordinary slot. The modulus, candidate and
multiplier are supplied on tape. -/
namespace Foundations.RSARevealImageTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DHM SchnorrM SchnorrM.SchnorrImpl NumberKit DLHashM
open DLHashMach (uG uG_inj uG_sc)
def prep (w e : ℕ) : Prog 42 :=
  rd 5 w [false] ⨾ rd 6 w [false] ⨾ rd 4 w [false] ⨾ emitW 12 (toBits e.size e)
def core : Prog 42 := map uG ModArith.powModP
def out (w : ℕ) := outG (k:=42) 1 15 w
def input (w n z u : ℕ) := encodeTuple [toBits w n,toBits w z,toBits w u]
def preSize (w e : ℕ) := 32*w+e.size+40

theorem shape (w e : ℕ) : Shape 0 (prep w e) core (out w) (preSize w e) (3*w+3) where
  lf_setup := ⟨lf_rd ..,lf_rd ..,lf_rd ..,lf_emitW ..⟩
  wf_setup := ⟨wf_rd ..,wf_rd ..,wf_rd ..,wf_emitW ..⟩
  cf_setup := cf_seq (cf_rd ..) (cf_seq (cf_rd ..) (cf_seq (cf_rd ..) (cf_emitW ..)))
  ng_core := rfl
  wf_core := WF.map uG_inj ModArith.wf_powModP
  tbC_core := by simp only [core,Prog.tbC_map,ModArith.tbC_powModP];decide
  tbD_core := by simp only [core,Prog.tbD_map,ModArith.tbD_powModP];decide
  lf_post := lf_outG .. 
  wf_post := wf_outG ..
  cf_post := cf_outG ..
  pc_pre := by simp [prep,pcount,pcount_rd,pcount_emitW,preSize];omega
  pc_post := (pcount_outG ..).le

noncomputable def machine (w e : ℕ) := machB 0 (prep w e) core (out w) (6*w+3)

theorem compute (w e n z u : ℕ) (hn : 1<n) (hnw : n<2^w) (hz : z<n) (hu : u<n) :
    (machine w e).run (input w n z u)=PMF.pure (encodeTuple [toBits w (u*z^e%n)]) := by
  have len : (input w n z u).length≤6*w+3+1 := by simp [input,encodeTuple_cons,encodeTuple_nil];omega
  rw [machine,run_machB (shape w e),BitString.uniformList_zero,PMF.pure_map,List.take_of_length_le len]
  let s := run (prep w e) (Function.update (inputStore (0 : Fin 42) (input w n z u)) 2 [])
  have ready : Blank19 s ∧ s 1=[] ∧ s 5=toBits w n++[false] ∧ s 6=toBits w z++[false] ∧
      s 4=toBits w u++[false] ∧ s 12=toBits e.size e := by
    unfold s prep
    simp only [run_seq]
    rw [run_rd (o:=5) (by decide) _ (toBits w n) (encodeTuple [toBits w z,toBits w u]) _
      (by simp [input,inputStore,frame_append]) _ (length_toBits ..)]
    rw [run_rd (o:=6) (by decide) _ (toBits w z) (encodeTuple [toBits w u]) _
      (by simp [frame_append]) _ (length_toBits ..)]
    rw [run_rd (o:=4) (by decide) _ (toBits w u) [] _ (by simp [frame_append,encodeTuple_nil]) _ (length_toBits ..),run_emitW]
    constructor
    · intro j hj
      have ne (i : Fin 42) (h : i.val<19) : j≠i := by intro eq;subst i;omega
      simp [Function.update_of_ne (ne 5 (by decide)),Function.update_of_ne (ne 6 (by decide)),
        Function.update_of_ne (ne 4 (by decide)),Function.update_of_ne (ne 12 (by decide)),
        Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 2 (by decide)),inputStore]
    · simp [inputStore]
  obtain ⟨blank,one,m,base,acc,ex⟩:=ready
  have mm : val (s (uG 3))=n := by change val (s 5)=n;rw [m,RSATDF.FSI.val_pad1 hnw]
  have ml : (s (uG 3)).length=w+1 := by change (s 5).length=_;simp [m]
  have b : val (s (uG 1))=z := by change val (s 6)=_;rw [base,RSATDF.FSI.val_pad1 (hz.trans hnw)]
  have a : val (s (uG 4))=u := by change val (s 4)=_;rw [acc,RSATDF.FSI.val_pad1 (hu.trans hnw)]
  have exp : val (s (uG 2))=e := by change val (s 12)=_;rw [ex,ModArith.toBits_lt_val (Nat.lt_size_self e)]
  have h:=ModArith.run_map_powModP uG_inj s (fun i hi => blank _ (uG_sc i hi))
    (show (s (uG 1)).length=(s (uG 3)).length by change (s 6).length=(s 5).length;simp [base,m])
    (show (s (uG 4)).length=(s (uG 3)).length by change (s 4).length=(s 5).length;simp [acc,m])
    (by intro empty;rw [empty] at mm;simp at mm;omega)
    (by rw [b,mm];exact hz) (by rw [a,mm];exact hu) (by rw [mm,ml,pow_succ];omega)
  rw [ModArith.powModW,ml,mm,b,a,exp] at h
  change PMF.pure (run (outG 1 15 w) (run (map uG ModArith.powModP) s) 1)=_
  rw [h,run_outG (by decide : (15:Fin 42)≠1) _ _ (by change w≤(toBits (w+1) _).length;simp)]
  change PMF.pure (s 1++MultiTapeTM.frame ((toBits (w+1) _).take w))=_
  simp [one,ModArith.take_toBits _ _ _ (by omega : w≤w+1),encodeTuple_cons,encodeTuple_nil]

theorem cost (w e : ℕ) : (machine w e).cost≤
    (8018*400^4+1038*3^42*80000^2)*(w+e.size+1)^4 := by
  let X:=w+e.size+1
  have cs : core.size≤62000 := by simp [core,Prog.size_map,(ModArith.bounds_powModP 0).2.2]
  have h:=mach_cost_le (shape w e) cs (6*w+3) (400*X) (80000*X)
    (by dsimp [preSize,X];omega) (by dsimp [preSize,X];omega)
  have sq : X^2≤X^4 := Nat.pow_le_pow_right (by dsimp [X];omega) (by decide)
  unfold machine Machine.cost;apply h.trans
  rw [mul_pow,mul_pow,add_mul];dsimp only [X] at *;nlinarith
end Foundations.RSARevealImageTape
