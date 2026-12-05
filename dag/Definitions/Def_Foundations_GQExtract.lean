import Definitions.Def_Foundations_Impl_RSAHashSort
import Definitions.Def_Foundations_GQTape

/-! # Tape extraction from two accepting GQ conversations
The sorter and Bézout stages receive both challenges and responses. The
difference of two distinct challenges below the prime exponent is coprime
to it. Extraction requires neither the secret group order nor a known
preimage. -/
set_option maxRecDepth 4096
namespace Foundations.GQExtract
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires RSAHashUnitBranch RSAHashSort
theorem ordered_root {n : ℕ} [NeZero n] (w B e : ℕ) (Y A A' : (ZMod n)ˣ) (b b' : ℕ)
    (hn : 1<n) (hw : n<2^w) (hB : 0<B) (hb : b<b') (hb' : b'<2^B) (he : e.Prime)
    (hbe : b'<e) (hcol : A^e*Y^b=A'^e*Y^b') :
    ∃ X : (ZMod n)ˣ, X^e=Y ∧
    (ordered w B e).M.run (encodeTuple (inputs w B Y A A' b b')) = PMF.pure (toBits w (X:ZMod n).val) := by
  let ws := inputs w B Y A A' b b'
  let f := b'-b
  let r := A/A'
  let rwrd := toBits w (r:ZMod n).val
  have hws : ws.map List.length = sizes w B := by simp [ws,inputs,sizes]
  have hfb : f<2^B := (Nat.sub_le ..).trans_lt hb'
  have hf : f<e := (Nat.sub_le ..).trans_lt hbe
  have hfp : 0<f := Nat.sub_pos_of_lt hb
  have hc : f.Coprime e := (he.coprime_iff_not_dvd.mpr fun h => (Nat.not_le_of_lt hf) (Nat.le_of_dvd hfp h)).symm
  have hd := RSAHashDifference.run_machine false B b' b hB hb' (hb.trans hb') (by intro _;omega)
  have hd' : (save (sizes w B) (.cat (.reg 5) (.reg 4)) (diff false B)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple (toBits B f::ws)) := by
    apply save_run _ _ _ _ _ hws
    simpa [diff,eval,ws,inputs,f] using hd
  have hr := groupPower w 1 n hn hw A' A 1 (by decide) true
  have er : A*signedUnit true A'^1=r := by simp [r,signedUnit,div_eq_mul_inv]
  rw [er] at hr
  have hratio : (ShamirRoot.seq (signed w 1) (unbox w)).M.run (AccumulatorSignedPower.input w 1 n
      (A:ZMod n).val (A':ZMod n).val 1 true)=PMF.pure rwrd := by
    rw [followed _ _ _ _ hr]
    exact AccumulatorBinding.unbox_run w (r:ZMod n).val
  have hr' : (save (B::sizes w B) ratioArg (ShamirRoot.seq (signed w 1) (unbox w))).M.run
      (encodeTuple (toBits B f::ws))=PMF.pure (encodeTuple (rwrd::toBits B f::ws)) := by
    apply save_run _ _ _ _ _ (by simp [hws])
    simpa [ratioArg,eval_tuple,eval,ws,inputs,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,
      encodeTuple_cons,encodeTuple_nil,toBits] using hratio
  have eqr : r^e=Y^f := by
    rw [show r=A/A' from rfl,div_pow,div_eq_iff_eq_mul]
    apply mul_right_cancel (b:=Y^b)
    calc A^e*Y^b=A'^e*Y^b' := hcol
         _ = A'^e*(Y^f*Y^b) := by rw [←pow_add,show f+b=b' by dsimp [f];omega]
         _ = (Y^f*A'^e)*Y^b := by ac_rfl
  have hef : e<2^(B+e.size) := (Nat.lt_size_self e).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hff : f<2^(B+e.size) := hfb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨z,hz,hrun⟩ := roots w (B+e.size) n (e:ℤ) (f:ℤ) r Y hn hw
    (by simpa using hef) (by simpa using hff) (by simpa using he.one_lt) (by simpa using hc) (by simpa using eqr)
  refine ⟨z,by simpa using hz,?_⟩
  have hpad : toBits B f ++ List.replicate e.size false=toBits (B+e.size) f :=
    RSATDF.InvModP.word_eq (by simp) (by rw [RSATDF.InvModP.val_append_rep,ModArith.toBits_lt_val hfb])
  have hreq := route_run (w::B::sizes w B) (rootArg B e) (rwrd::toBits B f::ws) (by simp [rwrd,hws])
  have hreq' : (route (w::B::sizes w B) (rootArg B e)).M.run (encodeTuple (rwrd::toBits B f::ws)) =
      PMF.pure (request w (B+e.size) n e f r Y false true) := hreq.trans (by
    simp [rootArg,eval_tuple,eval,ws,inputs,hpad,request,rwrd])
  have req : (ShamirRoot.algorithm w (B+e.size)).M.run (request w (B+e.size) n e f r Y false true) =
      PMF.pure (encodeTuple [toBits w (z:ZMod n).val]) := by simpa [show ¬((f:ℤ)<0) by omega] using hrun
  change (ordered w B e).M.run (encodeTuple ws)=_
  rw [ordered,followed _ _ _ _ hd',followed _ _ _ _ hr',followed _ _ _ _ hreq']
  rw [followed _ _ _ _ req]
  exact AccumulatorBinding.unbox_run .. 

theorem sorted_root {n : ℕ} [NeZero n] (w B e g : ℕ) (Y A A' : (ZMod n)ˣ) (b b' : ℕ)
    (hn : 1<n) (hw : n<2^w) (hB : 0<B) (hbb : b≠b') (hb : b<2^B) (hb' : b'<2^B) (he : e.Prime)
    (hbe : b<e) (hbe' : b'<e) (hcol : A^e*Y^b=A'^e*Y^b') :
    let ws := RSAHashFactorBranch.input true w B g n (Y:ZMod n).val (A:ZMod n).val (A':ZMod n).val b b'
    ∃ X : (ZMod n)ˣ, X^e=Y ∧ (RSAHashSort.algorithm w B e).M.run (encodeTuple ws)=PMF.pure (toBits w (X:ZMod n).val) := by
  let ws := RSAHashFactorBranch.input true w B g n (Y:ZMod n).val (A:ZMod n).val (A':ZMod n).val b b'
  let ks := RSAHashFactorBranch.sizes w B
  let o := decide (b<b')
  have hws : ws.map List.length=ks := by simp [ws,ks,RSAHashFactorBranch.input,RSAHashFactorBranch.sizes]
  have cmp : (save ks (.cat (.reg 6) (.reg 7)) (diff true B)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple ([o]::ws)) := by
    apply save_run _ _ _ _ _ hws
    simpa [eval,diff,ws,RSAHashFactorBranch.input,o] using RSAHashDifference.run_machine true B b b' hB hb hb' (by intro h;contradiction)
  have hls : ([o]::ws).map List.length=1::ks := by simp [hws]
  have hs := branch_run (bytes (1::ks)) (route (1::ks) (perm true)) (route (1::ks) (perm false))
    (encodeTuple ([o]::ws)) (by rw [enc_len,hls])
  rw [bit_tuple] at hs
  dsimp only
  rw [RSAHashSort.algorithm,followed _ _ _ _ cmp]
  by_cases ho : b<b'
  · rw [if_pos (show o=true from decide_eq_true ho)] at hs
    have h := route_run (1::ks) (perm true) ([o]::ws) hls
    have h' := hs.trans (h.trans (show _=PMF.pure (encodeTuple (inputs w B Y A A' b b')) by rfl))
    rw [followed _ _ _ _ h']
    exact ordered_root w B e Y A A' b b' hn hw hB ho hb' he hbe' hcol
  · rw [if_neg (show ¬o=true by simp [o,ho])] at hs
    have h := route_run (1::ks) (perm false) ([o]::ws) hls
    have h' := hs.trans (h.trans (show _=PMF.pure (encodeTuple (inputs w B Y A' A b' b)) by rfl))
    rw [followed _ _ _ _ h']
    exact ordered_root w B e Y A' A b' b hn hw hB (by omega) hb he hbe hcol.symm


def arg (w : ℕ) := tuple [.literal [true],.literal (toBits (2*w+2) 0),.reg 0,.reg 1,.reg 5,.reg 3,.reg 2,.reg 4]
noncomputable def extractor (w B e : ℕ) : Stage :=
  ShamirRoot.seq (route [w,w,B,w,B,w] (arg w)) (RSAHashSort.algorithm w B e)

theorem extract_run {n : ℕ} [NeZero n] (w B e : ℕ) (y t z z' : GQTape.U n) (c c' : Fin e)
    (hn : 1<n) (hw : n<2^w) (hB : 0<B) (he : e.Prime) (hc : c.val<2^B) (hc' : c'.val<2^B)
    (hne : c≠c') (ha : z^e=t*y^c.val) (hb : z'^e=t*y^c'.val) :
    ∃ x : GQTape.U n, x^e=y ∧ (extractor w B e).M.run
      (encodeTuple [toBits w n,GQTape.word w y,toBits B c.val,GQTape.word w z,toBits B c'.val,GQTape.word w z']) =
      PMF.pure (GQTape.word w x) := by
  let ws := [toBits w n,GQTape.word w y,toBits B c.val,GQTape.word w z,toBits B c'.val,GQTape.word w z']
  have hr := route_run [w,w,B,w,B,w] (arg w) ws (by simp [ws,GQTape.word])
  have hcol : z'^e*y^c.val=z^e*y^c'.val := by rw [ha,hb];ac_rfl
  have sort := sorted_root w B e 0 y z' z c.val c'.val hn hw hB (fun h => hne (Fin.ext h)) hc hc' he c.isLt c'.isLt hcol
  obtain ⟨x,hx,run⟩ := sort
  refine ⟨x,hx,?_⟩
  rw [extractor,followed _ _ _ _ hr]
  simpa [arg,ws,eval,RSAHashFactorBranch.input,GQTape.word,RSAHashBridge.encodeUnit] using run
end Foundations.GQExtract
