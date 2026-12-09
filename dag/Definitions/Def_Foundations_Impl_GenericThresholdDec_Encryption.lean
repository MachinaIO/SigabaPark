import Definitions.Def_Foundations_Impl_GenericThresholdDec_EncryptJobs
import Definitions.Def_Foundations_Impl_GenericThresholdDec_ShareInput

/-! # Share a message and encrypt every component under its server's public key -/
namespace Foundations.GenericThresholdDec.Encryption
set_option maxRecDepth 8192
open SigabaNeo
open GenericThresholdSig (Word Key)
def budget (B n : ℕ) := n*(40*(B+1))
noncomputable def machine (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :=
  let B := Bounds.cap (Bounds.size p b S E)
  (ShareInput.machine p S B).andThenLin ((EncryptJobs.machine B p.n (PKE.paramsWord b)).andThenLin
    (EncryptBatch.machine p E (budget B p.n)))

theorem args_bound (B : ℕ) (p : ThresholdDec.Params) (b : PKE.Params) (ks : List Word) (w d : Word)
    (hn : ks.length=p.n) (hk : ∀ k ∈ ks, k.length ≤ B) (hw : w.length ≤ B) (hd : d.length ≤ B)
    (hb : (PKE.paramsWord b).length ≤ B) :
    (encodeTuple (EncryptBatch.args p b (encodeTuple ks) d w)).length ≤ budget B p.n := by
  let xs := EncryptBatch.args p b (encodeTuple ks) d w
  have ha (x : Word) (hx : x ∈ xs) : x.length ≤ 12*B+7 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hin : i < p.n := by simpa [xs,EncryptBatch.args] using hi
    have hk' : i < ks.length := by omega
    have hp := hk ks[i] (List.getElem_mem ..)
    have ew := EncryptJobs.vec_eq B p.n w hw
    have hv : i < (EncryptJobs.vec B p.n w).length := by simpa [EncryptJobs.vec_len] using hin
    have hs := EncryptJobs.vec_width B p.n w (EncryptJobs.vec B p.n w)[i] (List.getElem_mem ..)
    have ek : decodeTuple p.n (encodeTuple ks) = ks := hn ▸ decodeTuple_encodeTuple ks
    simp [xs,EncryptBatch.args,Threshold.share,ek,← ew,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk',
      List.getElem?_eq_getElem hv,GGM.length_encodeTuple']; omega
  have h := GenericThresholdSig.PackTape.tuple_len id xs (12*B+7) ha
  simp only [List.map_id] at h
  have hl : xs.length = p.n := by simp [xs,EncryptBatch.args]
  exact h.trans (hl ▸ Nat.mul_le_mul_left p.n (by omega : 2*(12*B+7)+1 ≤ 40*(B+1)))

private theorem chain (P Q R : Machine) (x : Word) (μ : PMF Word) (input jobs : Word → Word)
    (ν : Word → PMF Word) (hp : P.run x = μ.map input)
    (hq : ∀ w ∈ μ.support, Q.run (input w) = PMF.pure (jobs w))
    (hr : ∀ w ∈ μ.support, R.run (jobs w) = ν w) :
    (P.andThenLin (Q.andThenLin R)).run x = μ.bind ν := by
  rw [Machine.run_andThenLin,hp,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  simp only [Function.comp_apply,Machine.run_andThenLin,hq w hw,PMF.pure_bind,hr w hw]

theorem machine_run (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (ks : List Key) (m d : Word) (hn : ks.length=p.n) (hk : ∀ k ∈ ks, k ∈ (PKE.keyGen b E).support)
    (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d) :
    (machine p b S E).run (encodeTuple [ThresholdDec.paramsWord p,(pack ks).1,m,d]) =
      (SecretSharing.share (Z:=words) (sp p) S m).bind (fun w =>
        (components p b E (pack ks).1 d w).map (fun cs => encodeTuple [encodeTuple cs])) := by
  let z := Bounds.size p b S E
  let B := Bounds.cap z
  have hnz : p.n ≤ z := by dsimp [z,Bounds.size]; omega
  have ht : (ThresholdDec.paramsWord p).length ≤ z := by dsimp [z,Bounds.size];omega
  have hb : (PKE.paramsWord b).length ≤ z := by dsimp [z,Bounds.size];omega
  have hc : PKE.cost E ≤ z := by dsimp [z,Bounds.size];omega
  have hsh : SecretSharing.cost S ≤ z := by dsimp [z,Bounds.size];omega
  have hz : z ≤ B := by dsimp [B,Bounds.cap]; nlinarith [Nat.zero_le (z*z)]
  have hs := Bounds.sp_len p
  have hp : (SecretSharing.paramsWord words (sp p)).length ≤ B := by dsimp [B,Bounds.cap]; nlinarith [Nat.zero_le (z*z)]
  have hd' := (Bounds.ad_le hd).trans (ht.trans hz)
  have hm' := (Bounds.msg_le hm).trans (ht.trans hz)
  have hpk := Bounds.keyvec_len b E ks z (hn ▸ hnz) hc hk
  have hpk' : (pack ks).1.length ≤ B := by dsimp [B,Bounds.cap];nlinarith
  let keys := ks.map Prod.fst
  have hkeys : keys.length = p.n := by simp [keys,hn]
  have hall (k : Word) (h : k ∈ keys) : k.length ≤ B := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact (Bounds.keys_le b E (hk q hq)).1.trans (hc.trans hz)
  apply chain (ShareInput.machine p S B) (EncryptJobs.machine B p.n (PKE.paramsWord b)) (EncryptBatch.machine p E (budget B p.n)) _
    (SecretSharing.share (Z:=words) (sp p) S m) (fun w => encodeTuple [w,encodeTuple keys,d])
    (fun w => encodeTuple (EncryptBatch.args p b (encodeTuple keys) d w)) _
  · exact ShareInput.machine_run _ _ _ _ _ _ hp (ht.trans hz) hpk' hm' hd'
  · intro w hw
    exact EncryptJobs.machine_run B p b keys w d hkeys hall hpk' ((Bounds.shares_le p S m hw).trans (hsh.trans hz)) hd' (hb.trans hz)
  · intro w hw
    exact EncryptBatch.machine_run _ _ _ _ _ _ _ (args_bound B p b keys w d hkeys hall ((Bounds.shares_le p S m hw).trans (hsh.trans hz)) hd' (hb.trans hz))

end Foundations.GenericThresholdDec.Encryption
