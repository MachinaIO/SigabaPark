import Definitions.Def_Foundations_Impl_ChaumPedersen_Commit

/-! # Chaum–Pedersen response and extraction machines
The shared scalar response and divided-difference extractor use the ModArith
programs for Schnorr with frame skips for the DH triple and paired commitment.
-/
namespace Foundations.ChaumPedersen.Scalar

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM NumberKit Commit

variable (P : ZpParams) (p : SigmaProtocol.Params)

def parseResp : Prog 42 :=
  setupC P ⨾ dropN 0 (Fpw P p) ⨾ rd 10 (Sw P) (pad P (Sw P)) ⨾ dropN 0 (2 * stmtLen P + 1) ⨾
    rd 11 (Sw P) (pad P (Sw P)) ⨾ rd 12 p.chalLen []
variable {P} in
theorem parse_Resp (X Y A C u : List Bool) (hY : Y.length = stmtLen P) (hX : X.length = Sw P)
    (hA : A.length = Sw P) (hc : C.length = p.chalLen) :
    let s := run (parseResp P p) (Function.update (inputStore 0
      (encodeTuple [pw P p, X, Y, A, C])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = X ++ pad P (Sw P) ∧ s 11 = A ++ pad P (Sw P) ∧
      s 12 = C := by
  intro s
  simp only [s, parseResp, run_seq]
  have hI := init_setupC P (encodeTuple [pw P p, X, Y, A, C]) u
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [pw P p, X, Y, A, C])) 2 u)
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  rw [run_skip s1 (pw P p) _ (by rw [hI.t0, frame_append]) (Fpw P p) rfl]
  rw [run_rd (o := 10) (by decide) _ X (encodeTuple [Y, A, C]) _ (by simp [frame_append]) _ hX]
  rw [run_skipW _ Y (encodeTuple [A, C]) (by simp [frame_append]) (stmtLen P) hY]
  rw [run_rd (o := 11) (by decide) _ A (encodeTuple [C]) _ (by simp [frame_append]) _ hA]
  rw [run_rd (o := 12) (by decide) _ C [] _ (by simp [frame_append, Prog.encodeTuple_nil]) _ hc]
  have hB := hI.blank19
  have hC := hI.consts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((((hB.update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _ |>.update
      (by decide) _
  · exact ((((((((hC.update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _)
  · simp [hI.t1]
  · simp [b10]
  · simp [b11]
  · simp [b12]

theorem shapeResp : Shape 0 (parseResp P p) coreP2 (postP2 P) (1+pcount (parseResp P p)) (pcount (postP2 P)) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _, lf_dropN' _, lf_rd _ _ _, lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_dropN _)
    (cf_seq (cf_rd _ _ _) (cf_rd _ _ _)))))
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_rd _ _ _, wf_dropN _ _, wf_rd _ _ _, wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uM2_inj ModArith.wf_mulModP, WF.map uS2_inj ModArith.wf_addModP⟩
  tbC_core := by simp only [coreP2, tbC, Prog.tbC_map, ModArith.tbC_mulModP, tbC_addModP]; omega
  tbD_core := by simp only [coreP2, tbD, Prog.tbD_map, ModArith.tbD_mulModP, tbD_addModP]; omega
  lf_post := lf_outG _ _ _
  cf_post := cf_outG _ _ _
  wf_post := wf_outG _ _ _
  pc_pre := le_rfl
  pc_post := le_rfl

def nResp := Fpw P p + 2*(stmtLen P + cmtLen P) + 4*(Sw P + p.chalLen) + 7
noncomputable def resp := machB 0 (parseResp P p) coreP2 (postP2 P) (nResp P p)

theorem resp_cost (hv : P.Valid) :
    (resp P p).cost ≤ (8018 * 300^4 + 1038 * 3^42 * 80000^2) *
        (P.width + p.secBits + p.chalLen + 1)^4 := by
  let X := P.width + p.secBits + p.chalLen + 1
  have hs := Sw_le hv
  have ha := len_pad P (Sw P)
  have hc := len_pad P p.chalLen
  have hN : nResp P p ≤ 100*X := by simp only [nResp,Fpw_eq,stmtLen,cmtLen,X]; omega
  have hA : 1+pcount (parseResp P p) ≤ 150*X := by
    simp only [parseResp,pcount,pcount_setupC,DHM.pcount_dropN,pcount_rd,List.length_nil,Fpw_eq,stmtLen,cmtLen,X]
    omega
  have hB : pcount (postP2 P) ≤ 10*X := by simp only [postP2,pcount_outG,X]; omega
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hm := mach_cost_le (shapeResp P p) size_coreP2 (nResp P p) (300*X) (80000*X) (by omega) (by omega)
  change _ ≤ _ * X^4
  have hh : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  calc _ ≤ _ := hm
       _ ≤ _ := by rw [mul_pow,mul_pow]; nlinarith only [hh]

def parseExt : Prog 42 :=
  setupC P ⨾ dropN 0 (Fpw P p) ⨾ dropN 0 (2 * stmtLen P + 1 + (2 * cmtLen P + 1)) ⨾
    rd 12 p.chalLen (pad P p.chalLen) ⨾ rd 10 (Sw P) (pad P (Sw P)) ⨾ rd 13 p.chalLen [] ⨾
    rd 11 (Sw P) []
variable {P} in
theorem parse_Ext (Y T C Z C' Z' u : List Bool) (hY : Y.length = stmtLen P) (hT : T.length = cmtLen P)
    (hC : C.length = p.chalLen) (hZ : Z.length = Sw P) (hC' : C'.length = p.chalLen)
    (hZ' : Z'.length = Sw P) :
    let s := run (parseExt P p) (Function.update (inputStore 0
      (encodeTuple [pw P p, Y, T, C, Z, C', Z'])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = Z ++ pad P (Sw P) ∧ s 11 = Z' ∧
      s 12 = C ++ pad P p.chalLen ∧ s 13 = C' := by
  intro s
  simp only [s, parseExt, run_seq]
  have hI := init_setupC P (encodeTuple [pw P p, Y, T, C, Z, C', Z']) u
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [pw P p, Y, T, C, Z, C', Z'])) 2 u)
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  have b13 := hI.blank 13 (by decide)
  rw [run_skip s1 (pw P p) _ (by rw [hI.t0, frame_append]) (Fpw P p) rfl]
  rw [NumberKit.run_dropN]
  simp only [Function.update_self]
  rw [frame_append Y,frame_append T,← List.append_assoc,
    show 2 * stmtLen P + 1 + (2 * cmtLen P + 1) = (MultiTapeTM.frame Y ++ MultiTapeTM.frame T).length by
      simp [Prog.length_frame,hY,hT],List.drop_left]
  rw [run_rd (o := 12) (by decide) _ C (encodeTuple [Z, C', Z']) _ (by simp [frame_append]) _ hC]
  rw [run_rd (o := 10) (by decide) _ Z (encodeTuple [C', Z']) _ (by simp [frame_append]) _ hZ]
  rw [run_rd (o := 13) (by decide) _ C' (encodeTuple [Z']) _ (by simp [frame_append]) _ hC']
  rw [run_rd (o := 11) (by decide) _ Z' [] _ (by simp [frame_append, Prog.encodeTuple_nil]) _ hZ']
  have hB := hI.blank19
  have hCs := hI.consts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 10 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    have : j ≠ 12 := by rintro rfl; simp at hj
    have : j ≠ 13 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hCs.h3, hCs.h4, hCs.h5, hCs.h6, hCs.h7, hCs.h8, hCs.h9]
  · simp [hI.t1]
  · simp [b10]
  · simp [b11]
  · simp [b12]
  · simp [b13]

theorem shapeExt : Shape 0 (parseExt P p) coreE (postE P) (1+pcount (parseExt P p)) (pcount (postE P)) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_dropN' _, lf_rd _ _ _, lf_rd _ _ _, lf_rd _ _ _,
    lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _)
    (cf_seq (cf_rd _ _ _) (cf_seq (cf_rd _ _ _) (cf_rd _ _ _))))))
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_dropN _ _, wf_rd _ _ _, wf_rd _ _ _, wf_rd _ _ _,
    wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uE1_inj ModArith.wf_mulModP, WF.map uE2_inj ModArith.wf_addModP,
    WF.map uE3_inj ModArith.wf_mulModP, WF.map uE4_inj ModArith.wf_addModP,
    WF.map uE5_inj ModArith.wf_powModP, WF.map uE6_inj ModArith.wf_mulModP⟩
  tbC_core := by
    simp only [coreE, tbC, Prog.tbC_map, ModArith.tbC_mulModP, tbC_addModP, ModArith.tbC_powModP]
    omega
  tbD_core := by
    simp only [coreE, tbD, Prog.tbD_map, ModArith.tbD_mulModP, tbD_addModP, ModArith.tbD_powModP]
    omega
  lf_post := lf_outG _ _ _
  cf_post := cf_outG _ _ _
  wf_post := wf_outG _ _ _
  pc_pre := le_rfl
  pc_post := le_rfl

def nExt := Fpw P p + 2*(stmtLen P + cmtLen P) + 4*(Sw P + p.chalLen) + 7
noncomputable def ext := machB 0 (parseExt P p) coreE (postE P) (nExt P p)

theorem ext_cost (hv : P.Valid) :
    (ext P p).cost ≤ (8018 * 300^4 + 1038 * 3^42 * 80000^2) *
        (P.width + p.secBits + p.chalLen + 1)^4 := by
  let X := P.width + p.secBits + p.chalLen + 1
  have hs := Sw_le hv
  have ha := len_pad P (Sw P)
  have hc := len_pad P p.chalLen
  have hN : nExt P p ≤ 100*X := by simp only [nExt,Fpw_eq,stmtLen,cmtLen,X]; omega
  have hA : 1+pcount (parseExt P p) ≤ 150*X := by
    simp only [parseExt,pcount,pcount_setupC,DHM.pcount_dropN,pcount_rd,List.length_nil,Fpw_eq,stmtLen,cmtLen,X]
    omega
  have hB : pcount (postE P) ≤ 10*X := by simp only [postE,pcount_outG,X]; omega
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hm := mach_cost_le (shapeExt P p) size_coreE (nExt P p) (300*X) (80000*X) (by omega) (by omega)
  change _ ≤ _ * X^4
  have hh : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  calc _ ≤ _ := hm
       _ ≤ _ := by rw [mul_pow,mul_pow]; nlinarith only [hh]

private theorem lenY (hv : P.Valid) (y : ZMod P.q × ZMod P.q × ZMod P.q) :
    ((model P hv).yword y).length = stmtLen P := by
  obtain ⟨u,v,w⟩ := y
  change (encodeTuple [LinearSigma.groupWord P hv u, encodeTuple [LinearSigma.groupWord P hv v,
    LinearSigma.groupWord P hv w]]).length = _
  simp [group_eq, Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,stmtLen]
  omega

variable {P}
theorem run_resp (hv : P.Valid) (x a : ZMod P.q) (y : ZMod P.q × ZMod P.q × ZMod P.q)
    (c : List Bool) (hc : SigmaProtocol.IsChal p c) :
    (resp P p).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv) p,(model P hv).xword x,
      (model P hv).yword y,(model P hv).xword a,c]) =
    PMF.pure (encodeTuple [(model P hv).xword (a + LinearSigma.challenge P.q c * x)]) := by
  haveI := Schnorr.fact_q hv
  let Y := (model P hv).yword y
  have hy : Y.length = stmtLen P := lenY _ hv y
  have hlen : c.length = p.chalLen := hc
  change (machB _ _ _ _ _).run (encodeTuple [pw P p,Schnorr.sc P x.val,Y,Schnorr.sc P a.val,c]) = _
  rw [run_machB (shapeResp P p),BitString.uniformList_zero,PMF.pure_map,List.take_of_length_le (by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Fpw,nResp,Prog.length_frame,length_sc,hy,hlen]; omega)]
  obtain ⟨hb,hc₀,h1,h10,h11,h12⟩ := parse_Resp (P := P) p _ Y _ c [] hy (length_sc x.val) (length_sc a.val) hlen
  rw [out_core_P2 hv _ hb hc₀ (by rw [h10]; exact length_pad_app (length_sc _) (Sw_lt_W hv).le)
    (by rw [h10,val_pad_app,val_sc hv (ZMod.val_lt _)]; exact ZMod.val_lt _)
    (by rw [h11]; exact length_pad_app (length_sc _) (Sw_lt_W hv).le)
    (by rw [h11,val_pad_app,val_sc hv (ZMod.val_lt _)]; exact ZMod.val_lt _),h1,h10,h11,h12,
    val_pad_app,val_pad_app,val_sc hv (ZMod.val_lt _),val_sc hv (ZMod.val_lt _)]
  change PMF.pure _ = PMF.pure (encodeTuple [Schnorr.sc P (a + (Schnorr.cval c : ZMod P.q) * x).val])
  simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,sc_eq,ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,
    cval_eq_val,Nat.mul_comm]

theorem run_ext (hv : P.Valid) (hcq : 2^p.chalLen ≤ P.q) (a b : ZMod P.q)
    (y : ZMod P.q × ZMod P.q × ZMod P.q) (v : ZMod P.q × ZMod P.q)
    (c d : List Bool) (hc : SigmaProtocol.IsChal p c) (hd : SigmaProtocol.IsChal p d) (hne : c ≠ d) :
    (ext P p).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv) p,(model P hv).yword y,
      (model P hv).vword v,c,(model P hv).xword a,d,(model P hv).xword b]) =
    PMF.pure (encodeTuple [(model P hv).xword
      ((LinearSigma.challenge P.q c - LinearSigma.challenge P.q d)⁻¹ * (a-b))]) := by
  haveI := Schnorr.fact_q hv
  let Y := (model P hv).yword y
  let V := (model P hv).vword v
  have hy : Y.length = stmtLen P := lenY _ hv y
  have hV : V.length = cmtLen P := by
    change (encodeTuple [LinearSigma.groupWord P hv v.1, LinearSigma.groupWord P hv v.2]).length = _
    simp [group_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,cmtLen]; omega
  have hc₁ : c.length = p.chalLen := hc
  have hd₁ : d.length = p.chalLen := hd
  change (machB _ _ _ _ _).run (encodeTuple [pw P p,Y,V,c,Schnorr.sc P a.val,d,Schnorr.sc P b.val]) = _
  rw [run_machB (shapeExt P p),BitString.uniformList_zero,PMF.pure_map,List.take_of_length_le (by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Fpw,nExt,Prog.length_frame,length_sc,hy,hV,hc₁,hd₁]; omega)]
  obtain ⟨hb,hc₀,h1,h10,h11,h12,h13⟩ := parse_Ext (P := P) p Y V c _ d _ [] hy hV hc₁ (length_sc a.val) hd₁ (length_sc b.val)
  have hcv : val c < P.q := lt_of_lt_of_le (hc₁ ▸ val_lt c) hcq
  rw [out_core_E hv _ hb hc₀ (by rw [h10]; exact length_pad_app (length_sc _) (Sw_lt_W hv).le)
    (by rw [h10,val_pad_app,val_sc hv (ZMod.val_lt _)]; exact ZMod.val_lt _)
    (by rw [h12]; exact length_pad_app hc₁ (chal_lt_W p hv hcq).le)
    (by rwa [h12,val_pad_app]),h1,h10,h11,h12,h13,val_pad_app,val_pad_app,val_sc hv (ZMod.val_lt _),
    val_sc hv (ZMod.val_lt _),ext_value p hv hcq hc₁ hd₁ hne,← sc_eq]
  change PMF.pure _ = PMF.pure (encodeTuple [Schnorr.sc P (((Schnorr.cval c : ZMod P.q) - Schnorr.cval d)⁻¹ * (a-b)).val])
  simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Schnorr.exw,mul_comm]

end Foundations.ChaumPedersen.Scalar
