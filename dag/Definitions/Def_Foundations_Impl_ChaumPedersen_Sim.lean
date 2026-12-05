import Definitions.Def_Foundations_Impl_ChaumPedersen_Commit
import Definitions.Def_Foundations_Impl_Okamoto_Commit

/-! # The Chaum–Pedersen simulator
Compute the first prover's two powers at the sampled response, then multiply
by the challenge powers of the two targets using the negated scalar challenge.
-/
namespace Foundations.ChaumPedersen.Sim

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM.ElG NumberKit Commit

variable (P : ZpParams) (p : SigmaProtocol.Params)

def setupS : Prog 42 :=
  setupC P ⨾ dropN 0 (Fpw P p) ⨾ rd 17 (stmtLen P) [] ⨾ rd 12 p.chalLen [] ⨾
    .prim (.copy 0 17) ⨾ rd 11 P.width [false] ⨾ rd 18 (cmtLen P) [] ⨾
    .prim (.copy 0 18) ⨾ rd 15 P.width [false] ⨾ rd 16 P.width [false] ⨾ .prim (.clear 18)

def negMap : Fin 20 → Fin 42 := ![17,7,12,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
def firstMap : Fin 28 → Fin 42 := ![11,15,17,5,13,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def secondMap : Fin 28 → Fin 42 := ![12,16,17,5,14,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
theorem neg_inj : Function.Injective negMap := by decide
theorem first_inj : Function.Injective firstMap := by decide
theorem second_inj : Function.Injective secondMap := by decide
theorem neg_scratch : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (negMap i).val := by decide
theorem first_scratch : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (firstMap i).val := by decide
theorem second_scratch : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (secondMap i).val := by decide

def core : Prog 42 := coreA ⨾ map negMap ModArith.mulModP ⨾ map firstMap ModArith.powModP ⨾ map secondMap ModArith.powModP
def postS : Prog 42 := .prim (.copy 13 11) ⨾ .prim (.copy 14 12) ⨾ Commit.post P
def limit := Fpw P p + 2*stmtLen P + 2*p.chalLen + 2
def A (t : ℕ) := 3*t+1+pcount (setupS P p)
def B := pcount (postS P)

theorem shapeS (t : ℕ) : Shape t (setupS P p) core (postS P) (A P p t) (B P) where
  lf_setup := ⟨lf_setupC _,lf_dropN' _,lf_rd _ _ _,lf_rd _ _ _,trivial,lf_rd _ _ _,lf_rd _ _ _,trivial,
    lf_rd _ _ _,lf_rd _ _ _,trivial⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_rd _ _ _)
    (cf_seq (cf_prim _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_prim _)
      (cf_seq (cf_rd _ _ _) (cf_seq (cf_rd _ _ _) (cf_prim _))))))))))
  wf_setup := ⟨wf_setupC _,wf_dropN _ _,wf_rd _ _ _,wf_rd _ _ _,trivial,wf_rd _ _ _,wf_rd _ _ _,trivial,
    wf_rd _ _ _,wf_rd _ _ _,trivial⟩
  ng_core := rfl
  wf_core := ⟨⟨WF.map uZ_inj ModArith.wf_mulModP,WF.map uS1_inj ModArith.wf_powModP,
    WF.map uX_inj ModArith.wf_powModP⟩,WF.map neg_inj ModArith.wf_mulModP,
    WF.map first_inj ModArith.wf_powModP,WF.map second_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [core,coreA,tbC,Prog.tbC_map,ModArith.tbC_mulModP,ModArith.tbC_powModP]; omega
  tbD_core := by simp only [core,coreA,tbD,Prog.tbD_map,ModArith.tbD_mulModP,ModArith.tbD_powModP]; omega
  lf_post := ⟨trivial,trivial,(Commit.shape P p t).lf_post⟩
  cf_post := cf_seq (cf_prim _) (cf_seq (cf_prim _) (Commit.shape P p t).cf_post)
  wf_post := ⟨trivial,trivial,(Commit.shape P p t).wf_post⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machineS (t : ℕ) := machB t (setupS P p) core (postS P) (limit P p)

variable {P}

theorem setup_run (hv : P.Valid) (u v w : ZMod P.q) (c coins : List Bool) (hc : SigmaProtocol.IsChal p c) :
    let y := (model P hv).yword (u,v,w)
    let s := run (setupS P p) (Function.update (inputStore 0 (encodeTuple [pw P p,y,c])) 2 coins)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 2 = coins ∧ s 11 = P.elt u.val ++ [false] ∧
    s 15 = P.elt v.val ++ [false] ∧ s 16 = P.elt w.val ++ [false] ∧ s 12 = c ∧ s 18 = [] := by
  intro y s
  let vw := encodeTuple [P.elt v.val,P.elt w.val]
  have ey : y = encodeTuple [P.elt u.val,vw] := by
    change encodeTuple [_,encodeTuple [_,_]] = _
    simp only [group_eq,vw]
  have hvw : vw.length = cmtLen P := by
    simp [vw,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,cmtLen]; omega
  have hy : y.length = stmtLen P := by
    simp [ey,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,hvw,cmtLen,stmtLen]; omega
  have hI := init_setupC P (encodeTuple [pw P p,y,c]) coins
  simp only [s,setupS,run_seq]
  rw [run_skip _ (pw P p) (encodeTuple [y,c]) (by rw [hI.t0,frame_append]) (Fpw P p) rfl]
  rw [run_rd (o := 17) (by decide) _ y (encodeTuple [c]) [] (by simp [frame_append]) _ hy]
  rw [run_rd (o := 12) (by decide) _ c [] [] (by simp [frame_append,Prog.encodeTuple_nil]) _ hc]
  simp only [run_prim,Prim.apply]
  rw [run_rd (o := 11) (by decide) _ (P.elt u.val) (encodeTuple [vw]) [false] (by
    simp [hI.blank 17 (by decide)]
    exact ey.trans (frame_append _ _)) _ (ElGamalM.ElG.length_elt _)]
  rw [run_rd (o := 18) (by decide) _ vw [] [] (by simp [frame_append,Prog.encodeTuple_nil]) _ hvw]
  rw [run_rd (o := 15) (by decide) _ (P.elt v.val) (encodeTuple [P.elt w.val]) [false] (by
    simp [hI.blank 18 (by decide)]
    exact frame_append _ _) _ (ElGamalM.ElG.length_elt _)]
  rw [run_rd (o := 16) (by decide) _ (P.elt w.val) [] [false] (by simp [frame_append,Prog.encodeTuple_nil]) _ (ElGamalM.ElG.length_elt _)]
  have hC := hI.consts
  constructor
  · intro j hj
    have j0 : j ≠ 0 := by rintro rfl; simp at hj
    have j11 : j ≠ 11 := by rintro rfl; simp at hj
    have j12 : j ≠ 12 := by rintro rfl; simp at hj
    have j15 : j ≠ 15 := by rintro rfl; simp at hj
    have j16 : j ≠ 16 := by rintro rfl; simp at hj
    have j17 : j ≠ 17 := by rintro rfl; simp at hj
    have j18 : j ≠ 18 := by rintro rfl; simp at hj
    simp [j0,j11,j12,j15,j16,j17,j18,hI.blank j (by omega : 10 ≤ j.val)]
  refine ⟨?_, ?_⟩
  · constructor <;> simp [hC.h3,hC.h4,hC.h5,hC.h6,hC.h7,hC.h8,hC.h9]
  · simp [hI.t1,hI.t2,hI.blank 11 (by decide),hI.blank 12 (by decide),hI.blank 15 (by decide),hI.blank 16 (by decide)]

/-- A field-indexed group element on a full-width arithmetic tape. -/
def gw (P : ZpParams) (x : ZMod P.q) := toBits (DHImpl.W P) (P.g ^ x.val % P.p)

theorem gw_val (hv : P.Valid) (x : ZMod P.q) : val (gw P x) = P.g ^ x.val % P.p :=
  ModArith.toBits_lt_val ((Nat.mod_lt _ hv.1.pos).trans (DHImpl.p_lt_W hv))

theorem group_step (hv : P.Valid) (s : Store 42) (B : Blank19 s) (C : Consts P s)
    (m : Fin 28 → Fin 42) (hm : Function.Injective m) (hs : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (m i).val)
    (hm₃ : m 3 = 5) (a b d : ZMod P.q) (ha : s (m 4) = gw P a)
    (hb : s (m 1) = P.elt b.val ++ [false]) (hd : val (s (m 2)) = d.val) :
    run (map m ModArith.powModP) s = Function.update s (m 0) (gw P (a+b*d)) := by
  have vb : val (s (m 1)) = P.g ^ b.val % P.p := by rw [hb,DHM.val_append_false,ElGamalM.ElG.val_elt hv]
  rw [run_pow hm hs s B P.p (by rw [hm₃,C.h5,DHImpl.val_Mw hv]) (by rw [hm₃,C.h5]; simp)
    (DHImpl.two_p_le hv) (by rw [hb]; simp [ElGamalM.ElG.length_elt,DHImpl.W])
    (by rw [ha]; simp [gw]) (by rw [vb]; exact Nat.mod_lt _ hv.1.pos)
    (by rw [ha,gw_val hv]; exact Nat.mod_lt _ hv.1.pos),ha,gw_val hv,vb,hd]
  congr 2
  have e := Okamoto.Commit.encoding hv b a d
  rw [group_eq, DHImpl.elt_eq] at e
  have ee := congrArg val e
  rw [ModArith.toBits_lt_val ((Nat.mod_lt _ hv.1.pos).trans (DHImpl.valid_facts hv).2.2.2),
    ModArith.toBits_lt_val ((Nat.mod_lt _ hv.1.pos).trans (DHImpl.valid_facts hv).2.2.2)] at ee
  exact ee.symm

theorem run_arith (hv : P.Valid) (u v w : ZMod P.q) (c : List Bool) (coins : List Bool)
    (s : Store 42) (hb : Blank19 s) (hc : Consts P s) (hu : s 11 = P.elt u.val ++ [false])
    (h₂ : s 2 = coins) (h₁₂ : s 12 = c) (hv' : s 15 = P.elt v.val ++ [false])
    (hw : s 16 = P.elt w.val ++ [false]) :
    let a : ZMod P.q := val coins
    let d : ZMod P.q := -(LinearSigma.challenge P.q c)
    let S := run core s
    S 11 = gw P (a+v*d) ∧ S 12 = gw P (u*a+w*d) ∧ S 10 = toBits (DHImpl.W P) a.val ∧
      S 18 = s 18 ∧ S 1 = s 1 ∧ S 0 = s 0 := by
  intro a d S
  haveI := Schnorr.fact_q hv
  have hq := hv.2.1.one_lt
  dsimp only [S,core,run_seq]
  let s₁ := Function.update (Function.update (Function.update s 10 (toBits (DHImpl.W P) a.val)) 13
    (gw P a)) 14 (gw P (u*a))
  have e₁ : run coreA s = s₁ := by
    rw [run_coreA hv _ s hb hc hu,h₂]
    simp [s₁,gw,a,ZMod.val_natCast,ZMod.val_mul]
  have ea : a.val = val coins % P.q := ZMod.val_natCast _ _
  have eua : (u*a).val = u.val * (val coins % P.q) % P.q := by rw [ZMod.val_mul,ea]
  rw [e₁]
  have hb₁ : Blank19 s₁ := ((hb.update (by decide) _).update (by decide) _).update (by decide) _
  have hc₁ : Consts P s₁ := ((hc.update (by decide) _).update (by decide) _).update (by decide) _
  rw [run_mulq hv neg_inj neg_scratch rfl s₁ hb₁ hc₁ (by change (s₁ 7).length = _; simp [hc₁.h7,QM1w])
    (by change val (s₁ 7) < _; rw [hc₁.h7,val_QM1w hv]; omega)]
  have ed : d.val = (P.q-1)*val c % P.q := by
    have hh : d = ((P.q-1 : ℕ) : ZMod P.q) * (val c : ZMod P.q) := by
      rw [cast_qm1 _ (by omega),neg_one_mul]
      simp [d,LinearSigma.challenge,cval_eq_val]
    rw [hh,← Nat.cast_mul,ZMod.val_natCast]
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [show negMap 0 = 17 from rfl,show negMap 1 = 7 from rfl,show negMap 2 = 12 from rfl,
    hc₁.h7,val_QM1w hv,show s₁ 12 = c by simp [s₁,h₁₂],← ed]
  let s₂ := Function.update s₁ 17 (toBits (DHImpl.W P) d.val)
  have hb₂ : Blank19 s₂ := hb₁.update (by decide) _
  have hc₂ : Consts P s₂ := hc₁.update (by decide) _
  have hd : val (s₂ 17) = d.val := by
    change val (toBits _ _) = _
    exact ModArith.toBits_lt_val ((ZMod.val_lt _).trans (q_lt_W hv))
  rw [group_step hv s₂ hb₂ hc₂ firstMap first_inj first_scratch rfl a v d
    (by change s₂ 13 = _; simp [s₂,s₁]) (by change s₂ 15 = _; simp [s₂,s₁,hv']) hd]
  simp only [show firstMap 0 = 11 from rfl]
  let s₃ := Function.update s₂ 11 (gw P (a+v*d))
  have hb₃ : Blank19 s₃ := hb₂.update (by decide) _
  have hc₃ : Consts P s₃ := hc₂.update (by decide) _
  rw [group_step hv s₃ hb₃ hc₃ secondMap second_inj second_scratch rfl (u*a) w d
    (by change s₃ 14 = _; simp [s₃,s₂,s₁]) (by change s₃ 16 = _; simp [s₃,s₂,s₁,hw])
    (by change val (s₃ 17) = _; simpa [s₃] using hd)]
  simp [show secondMap 0 = 12 from rfl,show firstMap 0 = 11 from rfl,s₁,s₂,s₃]

theorem output (hv : P.Valid) (u v w : ZMod P.q) (c coins : List Bool) (hc : SigmaProtocol.IsChal p c) :
    let y := (model P hv).yword (u,v,w)
    let a : ZMod P.q := val coins
    let d : ZMod P.q := -(LinearSigma.challenge P.q c)
    run (postS P) (run core (run (setupS P p)
      (Function.update (inputStore 0 (encodeTuple [pw P p,y,c])) 2 coins))) 1 =
      encodeTuple [(model P hv).vword (a+v*d,u*a+w*d),(model P hv).xword a] := by
  intro y a d
  obtain ⟨hb,hconst,h1,h2,hu,hv',hw,h12,h18⟩ := setup_run p hv u v w c coins hc
  obtain ⟨e11,e12,e10,e18,e1,_⟩ := run_arith hv u v w c coins _ hb hconst hu h2 h12 hv' hw
  dsimp only [y,a,d] at *
  have en := e18.trans h18
  have eo := e1.trans h1
  simp only [postS,Commit.post,run_seq,run_prim,Prim.apply]
  rw [run_outG (a := 13) (by decide) _ _ (by simp [e11,gw,DHImpl.W])]
  rw [run_outG (a := 14) (by decide) _ _ (by simp [e12,gw,DHImpl.W])]
  rw [run_outG (a := 18) (by decide) _ _ (by simp [en,e11,e12,gw,DHImpl.take_W,cmtLen]; omega)]
  rw [run_outG (a := 10) (by decide) _ _ (by have := Sw_lt_W hv; simp [e10]; omega)]
  change _ = encodeTuple [encodeTuple [LinearSigma.groupWord P hv _,LinearSigma.groupWord P hv _],Schnorr.sc P a.val]
  simp only [Function.update_apply]
  norm_num
  rw [eo,en,e11,e12,e10]
  simp [group_eq,gw,DHImpl.take_W,take_Sw hv,DHImpl.elt_eq,sc_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  rw [List.take_of_length_le (by simp [cmtLen]; omega)]
  simp [a,d,ZMod.val_natCast]

theorem run_simulate (hv : P.Valid) (t : ℕ) (y : ZMod P.q × ZMod P.q × ZMod P.q) (c : List Bool)
    (hc : SigmaProtocol.IsChal p c) :
    (machineS P p t).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv) p,(model P hv).yword y,c]) =
    (LinearSigma.draw P.q t).map fun a => encodeTuple [(model P hv).vword
      ((model P hv).linear y a - LinearSigma.challenge P.q c • (model P hv).target y),
      (model P hv).xword a] := by
  obtain ⟨u,v,w⟩ := y
  let Y := (model P hv).yword (u,v,w)
  change (machB _ _ _ _ _).run (encodeTuple [pw P p,Y,c]) = _
  have hy : Y.length = stmtLen P := by
    change (encodeTuple [LinearSigma.groupWord P hv u, encodeTuple [LinearSigma.groupWord P hv v,
      LinearSigma.groupWord P hv w]]).length = _
    simp [group_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,stmtLen]; omega
  have hc' : c.length = p.chalLen := hc
  rw [run_machB (shapeS P p t),List.take_of_length_le (by
    simp [limit,Fpw,Prog.encodeTuple_cons,Prog.encodeTuple_nil,hy,hc']; omega)]
  let F (a : ZMod P.q) := encodeTuple [(model P hv).vword (a+v*(-LinearSigma.challenge P.q c),
      u*a+w*(-LinearSigma.challenge P.q c)),(model P hv).xword a]
  calc _ = (BitString.uniformList t).map (fun coins => F (val coins)) := by
             congr 1
             funext coins
             exact output p hv u v w c coins hc
       _ = _ := by
         change (BitString.uniformList t).map ((fun n : ℕ => F n) ∘ val) = _
         rw [← PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp,LinearSigma.draw,PMF.map_comp]
         congr 1
         funext r
         change encodeTuple [_,_] = encodeTuple [_,_]
         congr 3 <;> ext <;> simp [F,model,LinearMap.prod_apply,sub_eq_add_neg,mul_comm]

theorem cost_bound (hv : P.Valid) (t : ℕ) :
    (machineS P p t).cost ≤ (8018*300^4 + 1038*3^42*110000^2) * (P.width+t+p.secBits+p.chalLen+1)^4 := by
  let X := P.width+t+p.secBits+p.chalLen+1
  have hs := Sw_le hv
  have ha : A P p t ≤ 160*X := by
    simp only [A,setupS,pcount,pcount_setupC,DHM.pcount_dropN,pcount_rd,List.length_nil,List.length_cons,
       Fpw_eq,stmtLen,cmtLen,X]; omega
  have hb : B P ≤ 30*X := by simp only [B,postS,Commit.post,pcount,pcount_outG,cmtLen,X]; omega
  have hn : limit P p ≤ 60*X := by simp [limit,Fpw_eq,stmtLen,X]; omega
  have hh := shapeS P p t
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hsize : core.size ≤ 90000 := by
    simp only [core,coreA,Prog.size,Prog.size_map,(ModArith.bounds_mulModP 0).2.2,(ModArith.bounds_powModP 0).2.2]; omega
  have ht := (time_machB_le hh (limit P p)).trans (clockB_le (Y := 300*X) (by omega))
  have hr := size_mprog_le hh
  have hZ := SchnorrM.descLen_le (S := (mprog t (setupS P p) core (postS P)).size + (limit P p + 3) + 2)
    (Z := 110000*X) (by omega)
  rw [← descLen_machB] at hZ
  have hpow : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  unfold machineS Machine.cost
  apply (add_le_add ht hZ).trans
  change _ ≤ _ * X^4
  rw [mul_pow,mul_pow]
  nlinarith only [hpow]

end Foundations.ChaumPedersen.Sim
