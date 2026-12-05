import Definitions.Def_Foundations_Impl_ChaumPedersen_Sim

/-! # Chaum–Pedersen verification by canonical re-encoding
Read the challenge and response at their canonical positions, reconstruct
both commitment components, and compare all three original frames with the
canonical triple. The loader retains one extra bit to detect long inputs.
-/
namespace Foundations.ChaumPedersen.Verify

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM ElGamalM.ElG NumberKit Commit

variable (P : ZpParams) (p : SigmaProtocol.Params)

def tailLen := 2*cmtLen P + 2*p.chalLen + 2*Sw P + 3
def cap := Fpw P p + 2*stmtLen P + 1 + tailLen P p

def setupV : Prog 42 :=
  setupC P ⨾ dropN 0 (Fpw P p) ⨾ rd 17 (stmtLen P) [] ⨾ .prim (.copy 14 0) ⨾
  dropN 0 (2*cmtLen P + 1) ⨾ unframeN 12 0 p.chalLen ⨾ unframeN 2 0 (Sw P) ⨾ .prim (.copy 1 12) ⨾
  .prim (.copy 0 17) ⨾ rd 11 P.width [false] ⨾ rd 18 (cmtLen P) [] ⨾
  .prim (.copy 0 18) ⨾ rd 15 P.width [false] ⨾ rd 16 P.width [false] ⨾ .prim (.clear 18) ⨾ .prim (.copy 0 14)

def postV : Prog 42 :=
  .prim (.clear 17) ⨾ outG 18 11 P.width ⨾ outG 18 12 P.width ⨾ outG 17 18 (cmtLen P) ⨾
  frmN 17 1 p.chalLen ⨾ outG 17 10 (Sw P) ⨾ .prim (.eq 0 17 2) ⨾ outG 1 2 1

def A := 1 + pcount (setupV P p)
def B := pcount (postV P p)

theorem shapeV : Shape 0 (setupV P p) Sim.core (postV P p) (A P p) (B P p) where
  lf_setup := by
    unfold setupV
    repeat' first | exact lf_setupC _ | exact lf_dropN' _ | exact lf_rd _ _ _ | exact lf_unframeN _ _ _ | exact trivial | constructor
  cf_setup := by
    unfold setupV
    repeat' first | exact cf_setupC _ | exact cf_dropN _ | exact cf_rd _ _ _ | exact cf_unframeN _ _ _ | exact cf_prim _ | apply cf_seq
  wf_setup := by
    unfold setupV
    repeat' first | exact wf_setupC _ | exact wf_dropN _ _ | exact wf_rd _ _ _ | exact wf_unframeN _ _ _ | exact trivial | constructor
  ng_core := (Sim.shapeS P p 0).ng_core
  wf_core := (Sim.shapeS P p 0).wf_core
  tbC_core := (Sim.shapeS P p 0).tbC_core
  tbD_core := (Sim.shapeS P p 0).tbD_core
  lf_post := ⟨trivial,lf_outG _ _ _,lf_outG _ _ _,lf_outG _ _ _,lf_frmN _ _ _,lf_outG _ _ _,trivial,lf_outG _ _ _⟩
  cf_post := by
    unfold postV
    repeat' first | exact cf_outG _ _ _ | exact cf_frmN _ _ _ | exact cf_prim _ | apply cf_seq
  wf_post := wf_of_lf _ ⟨trivial,lf_outG _ _ _,lf_outG _ _ _,lf_outG _ _ _,lf_frmN _ _ _,lf_outG _ _ _,trivial,lf_outG _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machineV := machB 0 (setupV P p) Sim.core (postV P p) (cap P p)

/-- The bits read at the payload positions of a bounded, possibly malformed frame. -/
def payload : ℕ → List Bool → List Bool
  | 0, _ => []
  | n+1, l => l.tail.take 1 ++ payload n l.tail.tail

theorem payload_le : ∀ n l, (payload n l).length ≤ n
  | 0, _ => by simp [payload]
  | n+1, l => by simp only [payload,List.length_append,List.length_take]; have := payload_le n l.tail.tail; omega

theorem parse_raw {o : Fin 42} (ho : o ≠ 0) : ∀ n (s : Store 42),
    run (unframeN o 0 n) s = Function.update (Function.update s o (s o ++ payload n (s 0))) 0 ((s 0).drop (2*n+1))
  | 0,s => by simp [unframeN,run_prim,Prim.apply,payload]
  | n+1,s => by
    simp only [unframeN,run_seq,run_prim,Prim.apply]
    rw [parse_raw ho n]
    funext j
    by_cases hj : j = 0
    · subst j
      simp [ho.symm,Nat.mul_add]
    · by_cases hj' : j = o
      · subst j; simp [ho,ho.symm,payload,List.append_assoc]
      · simp [hj,hj',ho.symm]

theorem payload_frame (u r : List Bool) : payload u.length (MultiTapeTM.frame u ++ r) = u := by
  induction u with
  | nil => rfl
  | cons b u ih => simpa [payload,Prog.frame_cons] using ih

def parsedC (R : List Bool) := payload p.chalLen (R.drop (2*cmtLen P+1))
def parsedZ (R : List Bool) := payload (Sw P) ((R.drop (2*cmtLen P+1)).drop (2*p.chalLen+1))

theorem setup_run (hv : P.Valid) (u v w : ZMod P.q) (R : List Bool) :
    let y := (model P hv).yword (u,v,w)
    let s := run (setupV P p) (Function.update (inputStore 0
      (MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame y ++ R))) 2 [])
    Blank19 s ∧ Consts P s ∧ s 1 = parsedC P p R ∧ s 2 = parsedZ P p R ∧
    s 11 = P.elt u.val ++ [false] ∧ s 15 = P.elt v.val ++ [false] ∧ s 16 = P.elt w.val ++ [false] ∧
    s 12 = parsedC P p R ∧ s 18 = [] ∧ s 0 = R := by
  intro y s
  let vw := encodeTuple [P.elt v.val,P.elt w.val]
  have ey : y = encodeTuple [P.elt u.val,vw] := by change encodeTuple [_,encodeTuple [_,_]] = _; simp only [group_eq,vw]
  have hvw : vw.length = cmtLen P := by simp [vw,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,cmtLen]; omega
  have hy : y.length = stmtLen P := by simp [ey,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,hvw,cmtLen,stmtLen]; omega
  have hI := init_setupC P (MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame y ++ R)) []
  simp only [s,setupV,run_seq]
  rw [run_skip _ (pw P p) (MultiTapeTM.frame y ++ R) hI.t0 (Fpw P p) rfl]
  rw [run_rd (o := 17) (by decide) _ y R [] (by simp) _ hy]
  simp only [run_prim,Prim.apply,run_dropN,parse_raw (by decide : (12 : Fin 42) ≠ 0),parse_raw (by decide : (2 : Fin 42) ≠ 0)]
  rw [run_rd (o := 11) (by decide) _ (P.elt u.val) (encodeTuple [vw]) [false]
    (by simp [hI.blank 17 (by decide)]; exact ey.trans (frame_append _ _)) _ (ElGamalM.ElG.length_elt _)]
  rw [run_rd (o := 18) (by decide) _ vw [] [] (by simp [frame_append,Prog.encodeTuple_nil]) _ hvw]
  rw [run_rd (o := 15) (by decide) _ (P.elt v.val) (encodeTuple [P.elt w.val]) [false]
    (by simp [hI.blank 18 (by decide)]; exact frame_append _ _) _ (ElGamalM.ElG.length_elt _)]
  rw [run_rd (o := 16) (by decide) _ (P.elt w.val) [] [false] (by simp [frame_append,Prog.encodeTuple_nil]) _ (ElGamalM.ElG.length_elt _)]
  have hC := hI.consts
  constructor
  · intro j hj
    have hne : ∀ i : Fin 42, i.val < 19 → j ≠ i := by intro i hi e; subst j; omega
    simp [hne 0 (by decide),hne 1 (by decide),hne 2 (by decide),hne 11 (by decide),hne 12 (by decide),hne 14 (by decide),hne 15 (by decide),hne 16 (by decide),hne 17 (by decide),hne 18 (by decide),hI.blank j (by omega : 10 ≤ j.val)]
  refine ⟨?_,?_⟩
  · constructor <;> simp [hC.h3,hC.h4,hC.h5,hC.h6,hC.h7,hC.h8,hC.h9]
  · simp [hI.t1,hI.t2,hI.blank 11 (by decide),hI.blank 12 (by decide),hI.blank 15 (by decide),hI.blank 16 (by decide),
      parsedC,parsedZ]

def Tword (hv : P.Valid) (y : ZMod P.q × ZMod P.q × ZMod P.q) (c : List Bool) (a : ZMod P.q) :=
  (model P hv).vword ((model P hv).linear y a - LinearSigma.challenge P.q c • (model P hv).target y)

def Acc (hv : P.Valid) (y : ZMod P.q × ZMod P.q × ZMod P.q) (T c z : List Bool) : Prop :=
  ∃ a, T = Tword P hv y c a ∧ z = (model P hv).xword a

theorem T_len (hv : P.Valid) (y : ZMod P.q × ZMod P.q × ZMod P.q) (c : List Bool) (a : ZMod P.q) :
    (Tword P hv y c a).length = cmtLen P := by
  change (encodeTuple [LinearSigma.groupWord P hv _, LinearSigma.groupWord P hv _]).length = _
  simp [group_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,cmtLen]; omega

theorem T_eq (hv : P.Valid) (u v w : ZMod P.q) (c : List Bool) (a : ZMod P.q) :
    Tword P hv (u,v,w) c a = (model P hv).vword
      (a+v*(-LinearSigma.challenge P.q c),u*a+w*(-LinearSigma.challenge P.q c)) := by
  unfold Tword
  congr 1
  ext <;> simp [model,LinearMap.prod_apply,sub_eq_add_neg,mul_comm]

theorem output (hv : P.Valid) (u v w : ZMod P.q) (R : List Bool) :
    let Y := (model P hv).yword (u,v,w)
    let C := parsedC P p R
    let a : ZMod P.q := val (parsedZ P p R)
    run (postV P p) (run Sim.core (run (setupV P p) (Function.update (inputStore 0
      (MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame Y ++ R))) 2 []))) 1 =
      encodeTuple [[decide (R = encodeTuple [Tword P hv (u,v,w) C a,C,(model P hv).xword a])]] := by
  intro Y C a
  obtain ⟨hb,hs,hm,hz,hu,hv',hw,hc,h18,h0⟩ := setup_run P p hv u v w R
  obtain ⟨e11,e12,e10,e18,e1,e0⟩ := Sim.run_arith hv u v w _ _ _ hb hs hu hz hc hv' hw
  have en := e18.trans h18
  have em := e1.trans hm
  have er := e0.trans h0
  have hC : (parsedC P p R).length ≤ p.chalLen := payload_le _ _
  dsimp only [Y,C,a]
  simp only [postV,run_seq,run_prim,Prim.apply]
  rw [run_outG (a := 11) (by decide) _ _ (by simp [e11,Sim.gw,DHImpl.W])]
  rw [run_outG (a := 12) (by decide) _ _ (by simp [e12,Sim.gw,DHImpl.W])]
  rw [run_outG (a := 18) (by decide) _ _ (by simp [e11,e12,en,Sim.gw,DHImpl.take_W,cmtLen]; omega)]
  rw [run_frmN (a := 1) (by decide) _ _ (by simp [em,hC])]
  rw [run_outG (a := 10) (by decide) _ _ (by have := Sw_lt_W hv; simp [e10]; omega)]
  rw [run_outG (a := 2) (by decide) _ _ (by simp)]
  simp only [Function.update_apply]
  norm_num
  rw [e11,e12,e10,en,em,er,T_eq]
  change _ = encodeTuple [[decide (_ = encodeTuple [encodeTuple [LinearSigma.groupWord P hv _,
    LinearSigma.groupWord P hv _],_, Schnorr.sc P _])]]
  simp [group_eq,Sim.gw,DHImpl.take_W,take_Sw hv,DHImpl.elt_eq,sc_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  rw [List.take_of_length_le (by simp [cmtLen]; omega)]

theorem check_iff (hv : P.Valid) (y : ZMod P.q × ZMod P.q × ZMod P.q)
    (T c z : List Bool) (hc : SigmaProtocol.IsChal p c) :
    let R := (encodeTuple [T,c,z]).take (tailLen P p + 1)
    let C := parsedC P p R
    let a : ZMod P.q := val (parsedZ P p R)
    (R = encodeTuple [Tword P hv y C a,C,(model P hv).xword a]) ↔ Acc P hv y T c z := by
  intro R C a
  haveI := Schnorr.fact_q hv
  have hl : C.length ≤ p.chalLen := payload_le _ _
  have lenx (b : ZMod P.q) : ((model P hv).xword b).length = Sw P := length_sc _
  constructor
  · intro e
    have he := congrArg List.length e
    have hRle : (encodeTuple [T,c,z]).length ≤ tailLen P p + 1 := by
      dsimp only [R] at he
      simp only [List.length_take,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.length_append,
        Prog.length_frame,List.length_nil,T_len,lenx,tailLen] at he ⊢
      omega
    rw [show R = encodeTuple [T,c,z] from List.take_of_length_le hRle] at e
    have h := encodeTuple_injective e
    simp only [List.cons.injEq,and_true] at h
    exact ⟨a,h.2.1 ▸ h.1,h.2.2⟩
  · rintro ⟨b,rfl,rfl⟩
    have he : (encodeTuple [Tword P hv y c b,c,(model P hv).xword b]).length ≤ tailLen P p + 1 := by
      simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,T_len,lenx,show c.length = p.chalLen from hc,tailLen]; omega
    have hR : R = encodeTuple [Tword P hv y c b,c,(model P hv).xword b] := List.take_of_length_le he
    have hdrop : R.drop (2*cmtLen P + 1) = encodeTuple [c,(model P hv).xword b] := by
      rw [hR,Prog.encodeTuple_cons,← T_len P hv y c b,← Prog.length_frame,List.drop_left]
    have hcc : C = c := by
      change payload p.chalLen _ = _
      rw [hdrop,← hc,Prog.encodeTuple_cons,payload_frame]
    have ha : a = b := by
      change (val (payload (Sw P) _) : ZMod P.q) = _
      rw [hdrop,Prog.encodeTuple_cons,← hc,← Prog.length_frame,List.drop_left,Prog.encodeTuple_cons,
        ← lenx b,payload_frame]
      change (val (Schnorr.sc P b.val) : ZMod P.q) = _
      rw [val_sc hv (ZMod.val_lt _),ZMod.natCast_zmod_val]
    rw [hcc,ha,hR]

open Classical in
theorem run_verify (hv : P.Valid) (y : ZMod P.q × ZMod P.q × ZMod P.q) (T c z : List Bool)
    (hc : SigmaProtocol.IsChal p c) :
    (machineV P p).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv) p,(model P hv).yword y,T,c,z]) =
      PMF.pure (encodeTuple [[decide (Acc P hv y T c z)]]) := by
  obtain ⟨u,v,w⟩ := y
  let Y := (model P hv).yword (u,v,w)
  change (machB _ _ _ _ _).run (encodeTuple [pw P p,Y,T,c,z]) = _
  have hY : Y.length = stmtLen P := by
    change (encodeTuple [LinearSigma.groupWord P hv u,encodeTuple [LinearSigma.groupWord P hv v,LinearSigma.groupWord P hv w]]).length = _
    simp [group_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,stmtLen]; omega
  have hpre : (MultiTapeTM.frame (pw P p) ++ MultiTapeTM.frame Y).length = Fpw P p + 2*stmtLen P + 1 := by
    simp [Fpw,hY]; omega
  have hcap : (MultiTapeTM.frame (pw P p) ++ MultiTapeTM.frame Y).length ≤ cap P p + 1 := by rw [hpre,cap]; omega
  rw [run_machB (shapeV P p),BitString.uniformList_zero,PMF.pure_map]
  rw [frame_append (pw P p),frame_append Y,← List.append_assoc,take_app_ge hcap,hpre,
    show cap P p + 1 - (Fpw P p + 2*stmtLen P + 1) = tailLen P p + 1 by unfold cap; omega,
    List.append_assoc,output P p hv u v w]
  simp only [propext (check_iff P p hv (u,v,w) T c z hc)]

theorem cost_bound (hv : P.Valid) :
    (machineV P p).cost ≤ (8018*420^4 + 1038*3^42*120000^2) * (P.width+p.secBits+p.chalLen+1)^4 := by
  let X := P.width+p.secBits+p.chalLen+1
  have hs := Sw_le hv
  have ha : A P p ≤ 190*X := by
    simp only [A,setupV,pcount,pcount_setupC,DHM.pcount_dropN,pcount_rd,DHM.pcount_unframeN,List.length_nil,List.length_cons,
       Fpw_eq,stmtLen,cmtLen,X]; omega
  have hb : B P p ≤ 70*X := by simp only [B,postV,pcount,pcount_outG,pcount_frmN,cmtLen,X]; omega
  have hn : cap P p ≤ 100*X := by simp [cap,tailLen,Fpw_eq,stmtLen,cmtLen,X]; omega
  have hh := shapeV P p
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hsize : Sim.core.size ≤ 90000 := by
    simp only [Sim.core,coreA,Prog.size,Prog.size_map,(ModArith.bounds_mulModP 0).2.2,(ModArith.bounds_powModP 0).2.2]; omega
  have ht := (time_machB_le hh (cap P p)).trans (clockB_le (Y := 420*X) (by omega))
  have hr := size_mprog_le hh
  have hZ := SchnorrM.descLen_le (S := (mprog 0 (setupV P p) Sim.core (postV P p)).size + (cap P p + 3) + 2)
    (Z := 120000*X) (by omega)
  rw [← descLen_machB] at hZ
  have hpow : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  unfold machineV Machine.cost
  apply (add_le_add ht hZ).trans
  change _ ≤ _ * X^4
  rw [mul_pow,mul_pow]
  nlinarith only [hpow]

end Foundations.ChaumPedersen.Verify
