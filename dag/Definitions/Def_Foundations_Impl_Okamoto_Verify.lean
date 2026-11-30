import Definitions.Def_Foundations_Impl_Okamoto_Sim
import Definitions.Def_Foundations_Impl_ChaumPedersen_Verify

/-! # Okamoto verification
Reconstruct the commitment, canonicalize both response coordinates and
compare the entire original challenge transcript with its canonical encoding.
-/
namespace Foundations.Okamoto.Verify
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM ElGamalM.ElG NumberKit
open ChaumPedersen.Verify (payload payload_le payload_frame parse_raw)
open Sim (paramWord prefixLen prefix_eq)
variable (P : ZpParams) (p : SigmaProtocol.Params)
def tailLen := 2*P.width+2*p.chalLen+2*Commit.pairLen P+3
def cap (H : List Bool) := prefixLen P p H + 2*P.width + 1 + tailLen P p
def setupV (H : List Bool) : Prog 42 :=
  setupC P ⨾ emitW 17 (H ++ [false]) ⨾ dropN 0 (prefixLen P p H) ⨾ rd 15 P.width [false] ⨾ .prim (.copy 14 0) ⨾
  dropN 0 (2*P.width+1) ⨾ unframeN 12 0 p.chalLen ⨾ unframeN 18 0 (Commit.pairLen P) ⨾ .prim (.copy 1 12) ⨾
  .prim (.copy 0 18) ⨾ unframeN 2 0 (Sw P) ⨾ unframeN 16 0 (Sw P) ⨾ .prim (.clear 18) ⨾ .prim (.copy 0 14)
def postV : Prog 42 :=
  .prim (.clear 17) ⨾ outG 17 12 P.width ⨾ frmN 17 1 p.chalLen ⨾
  outG 18 10 (Sw P) ⨾ outG 18 13 (Sw P) ⨾ outG 17 18 (Commit.pairLen P) ⨾ .prim (.eq 0 17 2) ⨾ outG 1 2 1
def A (H : List Bool) := 1+pcount (setupV P p H)
def B := pcount (postV P p)
theorem shapeV (H : List Bool) : Shape 0 (setupV P p H) Sim.core (postV P p) (A P p H) (B P p) where
  lf_setup := by
    unfold setupV
    repeat' first | exact lf_setupC _ | exact DHM.lf_emitW _ _ | exact lf_dropN' _ | exact lf_rd _ _ _ | exact lf_unframeN _ _ _ | exact trivial | constructor
  cf_setup := by
    unfold setupV
    repeat' first | exact cf_setupC _ | exact cf_emitW _ _ | exact cf_dropN _ | exact cf_rd _ _ _ | exact cf_unframeN _ _ _ | exact cf_prim _ | apply cf_seq
  wf_setup := by
    unfold setupV
    repeat' first | exact wf_setupC _ | exact wf_emitW _ _ | exact wf_dropN _ _ | exact wf_rd _ _ _ | exact wf_unframeN _ _ _ | exact trivial | constructor
  ng_core := (Sim.shapeS P p H 0).ng_core
  wf_core := (Sim.shapeS P p H 0).wf_core
  tbC_core := (Sim.shapeS P p H 0).tbC_core
  tbD_core := (Sim.shapeS P p H 0).tbD_core
  lf_post := ⟨trivial,lf_outG _ _ _,lf_frmN _ _ _,lf_outG _ _ _,lf_outG _ _ _,lf_outG _ _ _,trivial,lf_outG _ _ _⟩
  cf_post := by
    unfold postV
    repeat' first | exact cf_outG _ _ _ | exact cf_frmN _ _ _ | exact cf_prim _ | apply cf_seq
  wf_post := wf_of_lf _ ⟨trivial,lf_outG _ _ _,lf_frmN _ _ _,lf_outG _ _ _,lf_outG _ _ _,lf_outG _ _ _,trivial,lf_outG _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machineV (H : List Bool) := machB 0 (setupV P p H) Sim.core (postV P p) (cap P p H)

def parsedC (R : List Bool) := payload p.chalLen (R.drop (2*P.width+1))
def parsedZ (R : List Bool) := payload (Commit.pairLen P) ((R.drop (2*P.width+1)).drop (2*p.chalLen+1))
def parsedA (R : List Bool) := payload (Sw P) (parsedZ P p R)
def parsedB (R : List Bool) := payload (Sw P) ((parsedZ P p R).drop (2*Sw P+1))

theorem setup_run (h y : ZMod P.q) (R : List Bool) :
    let H := P.elt h.val
    let Y := P.elt y.val
    let s := run (setupV P p H) (Function.update (inputStore 0
      (MultiTapeTM.frame (paramWord P p H) ++ (MultiTapeTM.frame Y ++ R))) 2 [])
    Blank19 s ∧ Consts P s ∧ s 17 = H ++ [false] ∧ s 15 = Y ++ [false] ∧
    s 1 = parsedC P p R ∧ s 2 = parsedA P p R ∧ s 16 = parsedB P p R ∧
    s 12 = parsedC P p R ∧ s 18 = [] ∧ s 0 = R := by
  intro H Y s
  have hI := init_setupC P (MultiTapeTM.frame (paramWord P p H) ++ (MultiTapeTM.frame Y ++ R)) []
  simp only [s,setupV,run_seq,run_emitW]
  rw [run_skip _ (paramWord P p H) (MultiTapeTM.frame Y ++ R) (by simp [hI.t0]) (prefixLen P p H) rfl]
  rw [run_rd (o := 15) (by decide) _ Y R [false] (by simp) _ (ElGamalM.ElG.length_elt _)]
  simp only [run_prim,Prim.apply,run_dropN,parse_raw (by decide : (12 : Fin 42) ≠ 0),
    parse_raw (by decide : (18 : Fin 42) ≠ 0),parse_raw (by decide : (2 : Fin 42) ≠ 0),parse_raw (by decide : (16 : Fin 42) ≠ 0)]
  have hC := hI.consts
  constructor
  · intro j hj
    have hn : ∀ i : Fin 42, i.val < 19 → j ≠ i := by intro i hi e; subst j; omega
    simp [hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),hn 12 (by decide),hn 14 (by decide),hn 15 (by decide),hn 16 (by decide),hn 17 (by decide),hn 18 (by decide),hI.blank j (by omega : 10 ≤ j.val)]
  refine ⟨?_,?_⟩
  · constructor <;> simp [hC.h3,hC.h4,hC.h5,hC.h6,hC.h7,hC.h8,hC.h9]
  · simp [hI.t1,hI.t2,hI.blank 12 (by decide),hI.blank 15 (by decide),hI.blank 16 (by decide),
      hI.blank 17 (by decide),hI.blank 18 (by decide),parsedC,parsedA,parsedB,parsedZ]

def Tword (hv : P.Valid) (h y : ZMod P.q) (c : List Bool) (r : ZMod P.q × ZMod P.q) :=
  (model P hv h).vword (r.1+h*r.2-y*LinearSigma.challenge P.q c)
def Acc (hv : P.Valid) (h y : ZMod P.q) (T c z : List Bool) : Prop :=
  ∃ r, T = Tword P hv h y c r ∧ z = (model P hv h).xword r

theorem xlen (hv : P.Valid) (h : ZMod P.q) (r : ZMod P.q × ZMod P.q) :
    ((model P hv h).xword r).length = Commit.pairLen P := by
  change (encodeTuple [Schnorr.sc P r.1.val,Schnorr.sc P r.2.val]).length = _
  simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,length_sc,Commit.pairLen]; omega

theorem output (hv : P.Valid) (h y : ZMod P.q) (R : List Bool) :
    let C := parsedC P p R
    let a : ZMod P.q := val (parsedA P p R)
    let b : ZMod P.q := val (parsedB P p R)
    let H := P.elt h.val
    run (postV P p) (run Sim.core (run (setupV P p H) (Function.update (inputStore 0
      (MultiTapeTM.frame (paramWord P p H) ++ (MultiTapeTM.frame (P.elt y.val) ++ R))) 2 []))) 1 =
      encodeTuple [[decide (R = encodeTuple [Tword P hv h y C (a,b),C,(model P hv h).xword (a,b)])]] := by
  intro C a b H
  obtain ⟨hb,hconst,hh,hy,hm,ha,hb',hc,h18,h0⟩ := setup_run P p h y R
  obtain ⟨e12,e10,e13,e18,e1,e0⟩ := Sim.arith hv h y _ hb hconst hh hy
  rw [ha,hb',hc] at e12
  rw [ha] at e10
  rw [hb'] at e13
  have en := e18.trans h18
  have em := e1.trans hm
  have er := e0.trans h0
  have hC : (parsedC P p R).length ≤ p.chalLen := payload_le _ _
  dsimp only [H,C,a,b]
  simp only [postV,run_seq,run_prim,Prim.apply]
  rw [run_outG (a := 12) (by decide) _ _ (by simp [e12,ChaumPedersen.Sim.gw,DHImpl.W])]
  rw [run_frmN (a := 1) (by decide) _ _ (by simp [em,hC])]
  rw [run_outG (a := 10) (by decide) _ _ (by have := Sw_lt_W hv; simp [e10]; omega)]
  rw [run_outG (a := 13) (by decide) _ _ (by have := Sw_lt_W hv; simp [e13]; omega)]
  rw [run_outG (a := 18) (by decide) _ _ (by simp [en,e10,e13,take_Sw hv,Commit.pairLen]; omega)]
  rw [run_outG (a := 2) (by decide) _ _ (by simp)]
  simp only [Function.update_apply]; norm_num
  rw [e12,e10,e13,en,em,er]
  change _ = encodeTuple [[decide (_ = encodeTuple [LinearSigma.groupWord P hv _,_,
    encodeTuple [Schnorr.sc P _,Schnorr.sc P _]])]]
  simp [ChaumPedersen.Commit.group_eq,ChaumPedersen.Sim.gw,DHImpl.take_W,take_Sw hv,DHImpl.elt_eq,sc_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  rw [List.take_of_length_le (by simp [Commit.pairLen]; omega)]

theorem check_iff (hv : P.Valid) (h y : ZMod P.q) (T c z : List Bool) (hc : SigmaProtocol.IsChal p c) :
    let R := (encodeTuple [T,c,z]).take (tailLen P p + 1)
    let C := parsedC P p R
    let a : ZMod P.q := val (parsedA P p R)
    let b : ZMod P.q := val (parsedB P p R)
    (R = encodeTuple [Tword P hv h y C (a,b),C,(model P hv h).xword (a,b)]) ↔ Acc P hv h y T c z := by
  intro R C a b
  haveI := Schnorr.fact_q hv
  have hl : C.length ≤ p.chalLen := payload_le _ _
  have ltW (c' : List Bool) (r : ZMod P.q × ZMod P.q) : (Tword P hv h y c' r).length = P.width := length_grp _
  constructor
  · intro e
    have he := congrArg List.length e
    have hRle : (encodeTuple [T,c,z]).length ≤ tailLen P p+1 := by
      dsimp only [R] at he
      simp only [List.length_take,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.length_append,
        Prog.length_frame,List.length_nil,ltW,xlen,tailLen] at he ⊢
      omega
    rw [show R = encodeTuple [T,c,z] from List.take_of_length_le hRle] at e
    have ht := encodeTuple_injective e
    simp only [List.cons.injEq,and_true] at ht
    exact ⟨(a,b),ht.2.1 ▸ ht.1,ht.2.2⟩
  · rintro ⟨⟨a₀,b₀⟩,rfl,rfl⟩
    have he : (encodeTuple [Tword P hv h y c (a₀,b₀),c,(model P hv h).xword (a₀,b₀)]).length ≤ tailLen P p+1 := by
      simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,ltW,xlen,show c.length = p.chalLen from hc,tailLen]; omega
    have hR := List.take_of_length_le he
    change R = _ at hR
    have hdrop : R.drop (2*P.width+1) = encodeTuple [c,(model P hv h).xword (a₀,b₀)] := by
      rw [hR,Prog.encodeTuple_cons,← ltW c (a₀,b₀),← Prog.length_frame,List.drop_left]
    have hcc : C = c := by change payload p.chalLen _ = _; rw [hdrop,← hc,Prog.encodeTuple_cons,payload_frame]
    have hz : parsedZ P p R = encodeTuple [Schnorr.sc P a₀.val,Schnorr.sc P b₀.val] := by
      unfold parsedZ
      rw [hdrop,Prog.encodeTuple_cons,← hc,← Prog.length_frame,List.drop_left,Prog.encodeTuple_cons,
        ← xlen P hv h (a₀,b₀),payload_frame]
      rfl
    have ha : a = a₀ := by
      change (val (payload (Sw P) (parsedZ P p R)) : ZMod P.q) = _
      rw [hz,Prog.encodeTuple_cons,← length_sc (P := P) a₀.val,payload_frame,val_sc hv (ZMod.val_lt _),ZMod.natCast_zmod_val]
    have hb : b = b₀ := by
      change (val (payload (Sw P) ((parsedZ P p R).drop _)) : ZMod P.q) = _
      rw [hz,Prog.encodeTuple_cons,← length_sc (P := P) a₀.val,← Prog.length_frame,List.drop_left,Prog.encodeTuple_cons,
        length_sc,← length_sc (P := P) b₀.val,payload_frame,val_sc hv (ZMod.val_lt _),ZMod.natCast_zmod_val]
    rw [hcc,ha,hb,hR]

open Classical in
theorem run_verify (hv : P.Valid) (h y : ZMod P.q) (T c z : List Bool) (hc : SigmaProtocol.IsChal p c) :
    (machineV P p (P.elt h.val)).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv h) p,(model P hv h).yword y,T,c,z]) =
      PMF.pure (encodeTuple [[decide (Acc P hv h y T c z)]]) := by
  change (machB _ _ _ _ _).run (encodeTuple [paramWord P p (LinearSigma.groupWord P hv h),LinearSigma.groupWord P hv y,T,c,z]) = _
  simp only [ChaumPedersen.Commit.group_eq]
  let H := P.elt h.val
  have hpre : (MultiTapeTM.frame (paramWord P p H) ++ MultiTapeTM.frame (P.elt y.val)).length = prefixLen P p H + 2*P.width + 1 := by
    simp [prefixLen,ElGamalM.ElG.length_elt]; omega
  have hcap : (MultiTapeTM.frame (paramWord P p H) ++ MultiTapeTM.frame (P.elt y.val)).length ≤ cap P p H + 1 := by rw [hpre,cap]; omega
  rw [run_machB (shapeV P p H),BitString.uniformList_zero,PMF.pure_map]
  rw [frame_append (paramWord P p H),frame_append (P.elt y.val),← List.append_assoc,take_app_ge hcap,hpre,
    show cap P p H + 1 - (prefixLen P p H + 2*P.width + 1) = tailLen P p + 1 by unfold cap; omega,
    List.append_assoc,output P p hv h y]
  simp only [propext (check_iff P p hv h y T c z hc)]

theorem cost_bound (hv : P.Valid) (H : List Bool) (hH : H.length = P.width) :
    (machineV P p H).cost ≤ (8018*420^4 + 1038*3^42*120000^2) * (P.width+p.secBits+p.chalLen+1)^4 := by
  let X := P.width+p.secBits+p.chalLen+1
  have hs := Sw_le hv
  have ha : A P p H ≤ 190*X := by
    simp only [A,setupV,pcount,pcount_setupC,DHM.pcount_dropN,pcount_rd,DHM.pcount_unframeN,List.length_nil,List.length_cons,
       DHM.pcount_emitW,List.length_append,hH,prefix_eq P p hH,Commit.pairLen,X]; omega
  have hb : B P p ≤ 70*X := by simp only [B,postV,pcount,pcount_outG,pcount_frmN,Commit.pairLen,X]; omega
  have hn : cap P p H ≤ 100*X := by simp [cap,tailLen,DHM.pcount_emitW,List.length_append,hH,prefix_eq P p hH,Commit.pairLen,X]; omega
  have hh := shapeV P p H
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hsize : Sim.core.size ≤ 90000 := by
    simp only [Sim.core,Commit.core,coreP1,Prog.size,Prog.size_map,(ModArith.bounds_mulModP 0).2.2,(ModArith.bounds_powModP 0).2.2]; omega
  have ht := (time_machB_le hh (cap P p H)).trans (clockB_le (Y := 420*X) (by omega))
  have hr := size_mprog_le hh
  have hZ := SchnorrM.descLen_le (S := (mprog 0 (setupV P p H) Sim.core (postV P p)).size + (cap P p H + 3) + 2)
    (Z := 120000*X) (by omega)
  rw [← descLen_machB] at hZ
  have hpow : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  unfold machineV Machine.cost
  apply (add_le_add ht hZ).trans
  change _ ≤ _ * X^4
  rw [mul_pow,mul_pow]
  nlinarith only [hpow]

end Foundations.Okamoto.Verify
