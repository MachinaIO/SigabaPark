import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameCost
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Cost

/-! # Compiling the local auxiliary signing calls on an adaptive message -/
namespace Foundations.ThresholdSigningJobs
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP
open GenericThresholdSig (Word)

def job (fixed msg : Word) := fixed ++ MultiTapeTM.frame msg
def row (B : ℕ) (fixed : Word) : Prog 42 :=
  .prim (.copy 4 0) ⨾ putW 5 fixed ⨾ frmN 5 4 B ⨾ frmN 41 5 (3*B+1)
def program (B : ℕ) : List Word → Prog 42
  | [] => Prog.nop 0
  | f::fs => row B f ⨾ program B fs

def store (m out : Word) := Function.update (inputStore (0:Fin 42) m) 41 out

theorem row_run (B : ℕ) (f m out : Word) (hf : f.length≤B) (hm : m.length≤B) :
    run (row B f) (store m out)=store m (out++MultiTapeTM.frame (job f m)) := by
  simp only [row,run_seq,run_prim,Prim.apply,run_putW]
  rw [run_frmN (by decide : (5:Fin 42)≠4) _ _ (by simpa [store,inputStore] using hm),
    run_frmN (by decide : (41:Fin 42)≠5) _ _ (by simp [store,inputStore,MultiTapeTM.length_frame]; omega)]
  funext i
  by_cases i=41 <;> by_cases i=4 <;> by_cases i=5 <;> simp_all [store,inputStore,Function.update_apply,job]

theorem program_run (B : ℕ) (fs : List Word) (m out : Word) (hf : ∀ f ∈ fs,f.length≤B) (hm : m.length≤B) :
    run (program B fs) (store m out)=store m (out++encodeTuple (fs.map (job · m))) := by
  induction fs generalizing out with
  | nil => simp [program,run_nop,encodeTuple_nil]
  | cons f fs ih =>
    rw [program,run_seq,row_run _ _ _ _ (hf f (by simp)) hm,ih _ (fun a h => hf a (by simp [h]))]
    simp [encodeTuple_cons,List.append_assoc]

theorem shape (B : ℕ) (fs : List Word) : (program B fs).LoopFree ∧ (program B fs).CoinFree := by
  induction fs with
  | nil => exact ⟨trivial,rfl⟩
  | cons f fs ih =>
    have a := coinFree_putW (5:Fin 42) f
    have b := cf_frmN (5:Fin 42) 4 B
    have c := cf_frmN (41:Fin 42) 5 (3*B+1)
    constructor
    · simp [program,row,LoopFree,lf_frmN,loopFree_putW,ih.1]
    · have d := ih.2
      simp only [CoinFree] at *
      simp [program,row,coinFreeB, *]

theorem count (B : ℕ) (fs : List Word) (hf : ∀ f ∈ fs,f.length≤B) :
    (program B fs).pcount ≤ fs.length*(30*B+20)+1 := by
  induction fs with
  | nil => simp [program,Prog.nop,pcount]
  | cons f fs ih =>
    have h := ih (fun a h => hf a (by simp [h]))
    have := hf f (by simp)
    simp [program,row,pcount,pcount_putW,pcount_frmN,Nat.add_mul];omega

noncomputable def prep (B : ℕ) (fs : List Word) := boundedM (program B fs) B

theorem prep_run (B : ℕ) (fs : List Word) (m : Word) (hf : ∀ f ∈ fs,f.length≤B) (hm : m.length≤B) :
    (prep B fs).run m=PMF.pure (encodeTuple (fs.map (job · m))) := by
  rw [prep,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by omega)]
  have init : store m []=inputStore 0 m := by funext i;by_cases i=41 <;> simp_all [store,inputStore,Function.update_apply]
  rw [← init,program_run _ _ _ _ hf hm]
  simp [store]

theorem prep_cost (B : ℕ) (fs : List Word) (hf : ∀ f ∈ fs,f.length≤B) :
    (prep B fs).cost ≤ (KM+6*3^42*65*241)*(B+fs.length*(30*B+20)+4)^2 := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := count B fs hf
  omega

def prefixes (pw : Word) (keys : List Word) := keys.map (fun sk => encodeTuple [pw,sk])
def capacity (B n : ℕ) := n*(6*B+3)

noncomputable def batch (b : Signature.Params) (S : Impl Signature.sig) (Q : Machine) (B : ℕ) (keys : List Word) :=
  (prep B (prefixes (Signature.paramsWord b) keys)).andThenLin
    (GenericThresholdSig.MapTape.applyAll (GenericThresholdDec.Wires.decoded (S.machine Signature.Alg.sign))
      Q (capacity B keys.length) keys.length)

theorem batch_run (b : Signature.Params) (S : Impl Signature.sig) (Q : Machine) (B : ℕ) (keys : List Word)
    (m : Word) (hf : ∀ f ∈ prefixes (Signature.paramsWord b) keys,f.length≤B) (hm : m.length≤B) :
    (batch b S Q B keys).run m =
    (Threshold.seqPMF (keys.map (fun sk => Signature.sign b S sk m))).bind (fun ws => Q.run (encodeTuple ws)) := by
  let fs := prefixes (Signature.paramsWord b) keys
  let xs := fs.map (job · m)
  have len : xs.length=keys.length := by simp [xs,fs,prefixes]
  have bound : (encodeTuple xs).length≤capacity B keys.length := by
    rw [← len]
    change (encodeTuple xs).length≤xs.length*(6*B+3)
    have small : ∀ x ∈ xs,x.length≤3*B+1 := by
      intro x hx
      obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hx
      have := hf f hf'
      simp [job,MultiTapeTM.length_frame];omega
    have aux (ws : List Word) (h : ∀ w ∈ ws,w.length≤3*B+1) :
        (encodeTuple ws).length≤ws.length*(6*B+3) := by
      induction ws with
      | nil => simp [encodeTuple_nil]
      | cons w ws ih =>
        have ha := h w (by simp)
        have tail := ih (fun a ha => h a (by simp [ha]))
        simp only [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,List.length_cons,Nat.add_mul,one_mul];omega
    exact aux xs small
  rw [batch,Machine.run_andThenLin,prep_run _ _ _ hf hm,PMF.pure_bind]
  change (GenericThresholdSig.MapTape.applyAll _ Q _ keys.length).run (encodeTuple xs)=_
  rw [←len,GenericThresholdSig.MapTape.applyAll_run _ _ xs _ (by simpa [len] using bound)]
  congr 2
  simp only [xs,fs,prefixes,List.map_map]
  apply List.map_congr_left
  intro sk _
  rw [Function.comp_apply,Function.comp_apply,GenericThresholdDec.Wires.decoded_run]
  rw [Signature.sign,Glue.out1_eq_map]
  simp [job,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rfl

open MerkleBounds in
theorem batch_cost {ι : Type} {z : ι → ℕ} (b : ι → Signature.Params) (S : ι → Impl Signature.sig)
    (Q : ι → Machine) (B : ι → ℕ) (keys : ι → List Word)
    (hq : Poly z (fun i => (Q i).cost)) (hb : Poly z B) (hn : Poly z (fun i => (keys i).length))
    (hs : Poly z (fun i => ((S i).machine Signature.Alg.sign).cost))
    (hf : ∀ i f, f ∈ prefixes (Signature.paramsWord (b i)) (keys i) → f.length≤B i) :
    Poly z (fun i => (batch (b i) (S i) (Q i) (B i) (keys i)).cost) := by
  have cap := hn.mul (((const 6).mul hb).add (const 3))
  have draws := GenericThresholdSig.BlameTape.map_cost (GenericThresholdDec.UniformCost.decoded hs) hq cap hn
  have scale := (hb.add (hn.mul (((const 30).mul hb).add (const 20)))).add (const 4)
  have pre := ((const (KM+6*3^42*65*241)).mul (scale.pow 2)).of_le
    (f:=fun i => (prep (B i) (prefixes (Signature.paramsWord (b i)) (keys i))).cost)
    (fun i => by simpa [prefixes] using prep_cost (B i) _ (hf i))
  exact GenericThresholdSig.KeyGenTape.seqCost pre draws

end Foundations.ThresholdSigningJobs
