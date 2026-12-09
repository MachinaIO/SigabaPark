import Definitions.Def_Foundations_NonceCounterWire

/-! The compiled CTR output stage consumes all public pad blocks. Its XOR
takes its length from the runtime message, including a final short block. -/
namespace Foundations.NonceStridePad
open SigabaNeo SigabaNeo.Tape Cslib Turing CTR CTRI Glue GlueP CTRPad

theorem body_full (enc : Bool) (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (k x m : List Bool) (hk : k.length=q.keyLen) (hx : x.length=q.inLen)
    (hm : m.length ≤ msgMax p) :
    let r := rounds q count
    (body enc p q r f).run (WinternitzBatch.state (encodeTuple [x,m]) (calls q r k x) []) =
      (padW q.inLen (PRF.eval q f k) x 0 r).map (output enc x m) := by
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
  simp [r,ys,js,calls,List.range_eq_range',List.map_map,Function.comp_def]

theorem dec_full (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (k x m : List Bool) (hk : k.length=q.keyLen) (hx : x.length=q.inLen)
    (hm : Cipher.IsMsg p m) :
    Cipher.dec p (CTRPad.impl p q count f) k (encodeTuple [x,m]) =
      (padW q.inLen (PRF.eval q f k) x 0 (rounds q count)).map (OTP.xorWord m) := by
  rw [Cipher.dec,out1_eq_map _ _ rfl]
  change (((inM false p q _).andThenLin (body false p q _ f)).run _).map StreamCipher.dec1 = _
  rw [Machine.run_andThenLin,dec_in _ _ _ _ _ _ hk hx (le_msgMax _ hm),PMF.pure_bind,
    body_full false p q count f hf k x m hk hx (le_msgMax _ hm),PMF.map_comp]
  simp [Function.comp_def,output,PRFMAC.dec1_encodeTuple_single]

end Foundations.NonceStridePad
