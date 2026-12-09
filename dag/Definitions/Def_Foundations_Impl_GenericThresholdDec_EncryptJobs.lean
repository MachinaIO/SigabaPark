import Definitions.Def_Foundations_Impl_GenericThresholdDec_EncryptRows

/-! # Decode arbitrary sharing outputs and route the component encryptions -/
namespace Foundations.GenericThresholdDec.EncryptJobs
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM EtMR
open GenericThresholdSig (Word)
open GenericThresholdSig.ShareTape (parts)
open EncryptRows (env regs rows job)
set_option maxHeartbeats 1200000

theorem field_bound (xs : List Word) (x : Word) (hx : x ∈ xs) : x.length ≤ (encodeTuple xs).length := by
  rw [GGM.length_encodeTuple']
  exact (by omega : x.length ≤ 2*x.length+1) |>.trans (List.le_sum_of_mem (List.mem_map_of_mem (f:=fun z : Word => 2*z.length+1) hx))

def vec (B n : ℕ) (w : Word) := if w = encodeTuple (parts B n w) then parts B n w else List.replicate n []
theorem vec_len (B n : ℕ) (w : Word) : (vec B n w).length = n := by
  unfold vec; split <;> simp [GenericThresholdSig.ShareTape.parts_len]
theorem vec_width (B n : ℕ) (w : Word) : ∀ x ∈ vec B n w, x.length ≤ B := by
  unfold vec; split
  · exact GenericThresholdSig.ShareTape.parts_width B n w
  · intro x hx; have e := List.eq_of_mem_replicate hx; simp [e]
theorem vec_eq (B n : ℕ) (w : Word) (hw : w.length ≤ B) : vec B n w = decodeTuple n w := by
  by_cases hc : ∃ xs : List Word, xs.length=n ∧ encodeTuple xs=w
  · obtain ⟨xs,rfl,rfl⟩ := hc
    rw [decodeTuple_encodeTuple]
    simp [vec,GenericThresholdSig.ShareTape.parts_valid B xs (fun x hx => (field_bound xs x hx).trans hw)]
  · have he : w ≠ encodeTuple (parts B n w) := fun h => hc ⟨_,GenericThresholdSig.ShareTape.parts_len ..,h.symm⟩
    simp [vec,he,decodeTuple,hc]

def ins : List (Fin 42) := [2,1,3]
def norm (B n : ℕ) (pw : Word) : Prog 42 := .prim (.copy 30 2) ⨾ GenericThresholdSig.ShareTape.code B B n ⨾
  .prim (.eq 2 33 34) ⨾ .ifBit 34 (.prim (.copy 2 33)) (putW 2 (encodeTuple (List.replicate n []))) ⨾ putW 4 pw ⨾ keepP regs
def core (B n : ℕ) (pw : Word) : Prog 42 := norm B n pw ⨾ rows B n ⨾ .prim (.copy 41 5)
noncomputable def machine (B n : ℕ) (pw : Word) := parseM ins (core B n pw) (B+1) (6*B+3)

theorem shape (B n : ℕ) (pw : Word) : (core B n pw).LoopFree ∧ (core B n pw).CoinFree := by
  have a := GenericThresholdSig.ShareTape.shape B B n
  have b := EncryptRows.shape B n
  have c := coinFree_putW (2:Fin 42) (encodeTuple (List.replicate n []))
  have d := coinFree_putW (4:Fin 42) pw
  have e := cf_keepP regs
  constructor
  · exact ⟨⟨trivial,a.1,trivial,⟨trivial,loopFree_putW ..⟩,loopFree_putW ..,lf_keepP ..⟩,b.1,trivial⟩
  · have f := a.2; have g := b.2
    simp only [Prog.CoinFree] at *
    simp [core,norm,Prog.coinFreeB, *]

theorem norm_run (B n : ℕ) (pw w pk d : Word) (hw : w.length ≤ B) :
    run (norm B n pw) (ld ins [w,pk,d]) = env pk (encodeTuple (vec B n w)) d pw [] := by
  let s := ld ins [w,pk,d]
  have e : Function.update s 30 (s 2) = GenericThresholdSig.ShareTape.state s w [] := by
    funext j; by_cases j=30 <;> by_cases j=33 <;> simp_all [s,ins,ld,updApp,GenericThresholdSig.ShareTape.state,Function.update_apply]
  change run (norm B n pw) s = _
  simp only [norm,run_seq,run_prim,Prim.apply,e]
  rw [GenericThresholdSig.ShareTape.code_run B B n s w [] hw (by simp [s,ins,ld,updApp])
    (by simp [s,ins,ld,updApp]) (by simp [s,ins,ld,updApp]),run_ifBit]
  let t := GenericThresholdSig.ShareTape.state s (GenericThresholdSig.ShareTape.rest n w) ([] ++ encodeTuple (parts B n w))
  let v := Function.update t 34 [decide (t 2 = t 33)]
  have a : t 2 = w := by simp [t,GenericThresholdSig.ShareTape.state,s,ins,ld,updApp]
  have b : t 33 = encodeTuple (parts B n w) := by simp [t,GenericThresholdSig.ShareTape.state]
  change run (keepP regs) (run (putW 4 pw)
    (if SigabaNeo.Tape.hd (v 34) then run (.prim (.copy 2 33)) v else run (putW 2 (encodeTuple (List.replicate n []))) v)) = _
  have flag : SigabaNeo.Tape.hd (v 34) = decide (w = encodeTuple (parts B n w)) := by simp [v,a,b,SigabaNeo.Tape.hd]
  rw [flag]
  by_cases hv : w = encodeTuple (parts B n w)
  · rw [if_pos (by simpa only [decide_eq_true_eq] using hv),run_putW,run_prim]
    have vv : vec B n w = parts B n w := if_pos hv
    apply HashSignS.keep_eq
    · intro j hj; simp [regs] at hj; rcases hj with rfl|rfl|rfl|rfl|rfl <;>
        simp [env,regs,ld,updApp,v,t,s,ins,Prim.apply,GenericThresholdSig.ShareTape.state,vv]
    · intro j hj; simp [regs] at hj; simp [env,regs,ld,updApp,Function.update_apply,hj]
  · rw [if_neg (by simpa only [decide_eq_true_eq] using hv),run_putW,run_putW]
    have vv : vec B n w = List.replicate n [] := if_neg hv
    apply HashSignS.keep_eq
    · intro j hj; simp [regs] at hj; rcases hj with rfl|rfl|rfl|rfl|rfl <;>
        simp [env,regs,ld,updApp,v,t,s,ins,GenericThresholdSig.ShareTape.state,vv]
    · intro j hj; simp [regs] at hj; simp [env,regs,ld,updApp,Function.update_apply,hj]

theorem machine_run (B : ℕ) (p : ThresholdDec.Params) (b : PKE.Params) (ks : List Word) (w d : Word)
    (hn : ks.length=p.n) (hk : ∀ k ∈ ks, k.length ≤ B) (hp : (encodeTuple ks).length ≤ B)
    (hw : w.length ≤ B) (hd : d.length ≤ B) (hb : (PKE.paramsWord b).length ≤ B) :
    (machine B p.n (PKE.paramsWord b)).run (encodeTuple [w,encodeTuple ks,d]) =
      PMF.pure (encodeTuple (EncryptBatch.args p b (encodeTuple ks) d w)) := by
  let ws := vec B p.n w
  have hl : ws.length = ks.length := (vec_len ..).trans hn.symm
  have he : List.zipWith (job (PKE.paramsWord b) d) ks ws = EncryptBatch.args p b (encodeTuple ks) d w := by
    apply List.ext_getElem
    · simp [EncryptBatch.args,hl,hn]
    · intro i h1 h2
      have hi : i < p.n := by simpa [EncryptBatch.args] using h2
      have hk' : i < ks.length := by omega
      have hw' : i < ws.length := by omega
      have ew : decodeTuple p.n w = ws := (vec_eq B p.n w hw).symm
      have ek : decodeTuple p.n (encodeTuple ks) = ks := hn ▸ decodeTuple_encodeTuple ks
      simp [EncryptBatch.args,job,Threshold.share,ek,ew,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk',List.getElem?_eq_getElem hw']
  rw [machine,run_parseM ins (by unfold ins Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ [w,encodeTuple ks,d] rfl
    (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> omega)
    (by simp only [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,encodeTuple_nil,List.length_nil]; omega),core,run_seq,norm_run _ _ _ _ _ _ hw,run_seq]
  have h := EncryptRows.rows_run B ks ws d (PKE.paramsWord b) [] hl hk (vec_width B p.n w) hd hb
  rw [hn] at h
  rw [h,run_prim,he]
  simp [Prim.apply,env,regs,ld,updApp]

end Foundations.GenericThresholdDec.EncryptJobs
