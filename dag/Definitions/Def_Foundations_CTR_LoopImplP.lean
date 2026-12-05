import Definitions.Def_Foundations_CTR_PadInput
import Definitions.Def_Foundations_CTR_PadOutput

/-! # CTR encryption and decryption with re-entrant PRF evaluation -/
namespace Foundations.CTRPad
open SigabaNeo SigabaNeo.Tape Cslib Turing CTR CTRI Glue GlueP

def rounds (q : PRF.Params) (count : ℕ) := if q.outLen=0 then 0 else count

noncomputable def body (enc : Bool) (p : Cipher.Params) (q : PRF.Params) (r : ℕ) (f : Impl PRF.sig) :=
  (eval q (auxBd p q) r f).andThenLin (outM enc (budget p q r) r)

noncomputable def mode (enc : Bool) (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (f : Impl PRF.sig) :=
  let r := rounds q count
  (inM enc p q r).andThenLin (body enc p q r f)

noncomputable def impl (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (f : Impl PRF.sig) : Impl Cipher.sig where
  machine a := mode (decide (a=Cipher.Alg.enc)) p q count f
  deterministic a ha := by
    have h : a≠Cipher.Alg.enc := by rintro rfl; simp [Cipher.sig] at ha
    simp only [h,decide_false]
    apply Carry.deterministic_andThenLin
    · exact LamportEntryU.det_parse _ _ _ _ (in_shape false ..).2
    · apply Carry.deterministic_andThenLin
      · exact WinternitzBatch.det _ (f.deterministic PRF.Alg.eval rfl) _ _ _
      · exact LamportEntryU.det_parse _ _ _ _ (out_shape ..).2

theorem body_run (enc : Bool) (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (k x m : List Bool) (hk : k.length=q.keyLen) (hx : x.length=q.inLen)
    (hm : m.length ≤ msgMax p) (hv : blocks q.outLen m ≤ count) (hdiv : blocks q.outLen m*q.outLen=m.length) :
    let r := rounds q count
    (body enc p q r f).run (WinternitzBatch.state (encodeTuple [x,m]) (calls q r k x) []) =
      (padW q.inLen (PRF.eval q f k) x 0 (blocks q.outLen m)).map (output enc x m) := by
  let r := rounds q count
  let js := calls q r k x
  let ys := js.map (outF (f.machine PRF.Alg.eval))
  have hj : js.length=r := by simp [js,calls]
  have ha : (encodeTuple [x,m]).length ≤ auxBd p q := by rw [PRFMAC.length_two,auxBd,hx]; omega
  have hg (c) (hc : c ∈ js) : (f.machine PRF.Alg.eval).run c = PMF.pure (MultiTapeTM.frame (outF (f.machine PRF.Alg.eval) c)) ∧
      (outF (f.machine PRF.Alg.eval) c).length=q.outLen := by
    by_cases h0 : q.outLen=0
    · simp [js,r,rounds,h0,calls] at hc
    · exact hM_calls q r f hf (Nat.pos_of_ne_zero h0) k hk x c hc
  have hJ := good_calls p q r k x _ hk ha
  have hp : (eval q (auxBd p q) r f).run (WinternitzBatch.state (encodeTuple [x,m]) js []) =
      PMF.pure (encodeTuple [encodeTuple [x,m],encodeTuple ys]) := by
    simpa only [eval,js,ys,List.map_id_fun,List.map_id] using
      WinternitzBatch.run_jobs (f.machine PRF.Alg.eval) id (outF (f.machine PRF.Alg.eval)) (fun c => c ∈ js)
        (encodeTuple [x,m]) js (auxBd p q) (width q) r ha hj (fun _ hc => hc)
        (fun c hc => (hJ.2.1 c hc).trans (Nat.le_add_right ..))
        (fun c hc => by rw [(hg c hc).2]; unfold width; omega) (fun c hc => (hg c hc).1)
  have hy : ∀ y ∈ ys,y.length=q.outLen := by
    intro y h; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h; exact (hg c hc).2
  have hl : ys.length=r := by simp [ys,hj]
  have hb := Glue.length_encodeTuple_eq ys q.outLen hy
  have hmul : r*(2*q.outLen+1) ≤ (r+1)*(2*width q+1) := Nat.mul_le_mul (by omega) (by unfold width; omega)
  have hn : (encodeTuple [encodeTuple [x,m],encodeTuple ys]).length ≤ budget p q r := by
    rw [PRFMAC.length_two,hb,hl]; unfold budget; omega
  have hw : ∀ y ∈ ys,y.length ≤ budget p q r := by
    intro y h;rw [hy _ h];have hh : 2*width q+1 ≤ (r+1)*(2*width q+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
    change _ ≤ 16*(inBd p q + auxBd p q + (r+1)*(2*width q+1) + q.inLen + 1)
    have : q.outLen ≤ width q := Nat.le_add_left ..
    omega
  change ((eval q (auxBd p q) r f).andThenLin _).run _=_
  have ho := out_run enc (budget p q r) x m ys hn hw
  rw [hl] at ho
  rw [Machine.run_andThenLin,hp,PMF.pure_bind,ho,padW_eq,PMF.pure_map]
  have hv' : blocks q.outLen m ≤ r := by
    by_cases h : q.outLen=0 <;> simp [r,rounds,h,blocks] at * <;> assumption
  have he := xor_calls q r f k x m _ hv' hdiv.symm (fun c hc => (hg c hc).2)
  cases enc <;> simp [output,ys,js,he]

theorem law (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (f : Impl PRF.sig) (hf : PRF.WellFormed q f)
    (hkey : p.keyLen=q.keyLen) (hv : ∀ m,Cipher.IsMsg p m → blocks q.outLen m ≤ count)
    (hd : ∀ m,Cipher.IsMsg p m → blocks q.outLen m*q.outLen=m.length) :
    IsCTRImpl p q f (impl p q count f) := by
  intro k hk
  have hk' := hk.trans hkey
  constructor
  · intro m hm
    unfold Cipher.enc
    rw [out1_eq_map _ _ rfl]
    change (((inM true p q _).andThenLin (body true p q _ f)).run _).map StreamCipher.dec1 = _
    rw [Machine.run_andThenLin,enc_in _ _ _ _ _ hk' (le_msgMax _ hm),PMF.bind_map,PMF.map_bind,encLaw]
    apply Probability.PMF.bind_congr_on_support
    intro x hx
    simp only [Function.comp_apply,body_run true p q count f hf k x m hk'
      (BitString.length_of_mem_support_uniformList hx) (le_msgMax _ hm) (hv _ hm) (hd _ hm),PMF.map_comp]
    simp [Function.comp_def,output,PRFMAC.dec1_encodeTuple_single]
  · intro x m hx hm
    unfold Cipher.dec
    rw [out1_eq_map _ _ rfl]
    change (((inM false p q _).andThenLin (body false p q _ f)).run _).map StreamCipher.dec1 = _
    rw [Machine.run_andThenLin,dec_in _ _ _ _ _ _ hk' hx (le_msgMax _ hm),PMF.pure_bind,
      body_run false p q count f hf k x m hk' hx (le_msgMax _ hm) (hv _ hm) (hd _ hm),PMF.map_comp]
    simp [decLaw,Function.comp_def,output,PRFMAC.dec1_encodeTuple_single]

end Foundations.CTRPad
