import Definitions.Def_Foundations_Impl_Okamoto_Sim

/-! # Okamoto's two-coordinate response and extractor
The extractor computes the inverse challenge difference once and uses it
in both divided differences. Register numbers 19 through 41 are scratch.
-/
namespace Foundations.Okamoto.Scalar
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM ElGamalM.ElG NumberKit
open Sim (paramWord prefixLen prefix_eq)
variable (P : ZpParams) (p : SigmaProtocol.Params)

def qw (x : ZMod P.q) := toBits (DHImpl.W P) x.val
def atQ (s : Store 42) (i : Fin 42) (x : ZMod P.q) := (s i).length = DHImpl.W P ∧ val (s i) = x.val

variable {P}
theorem at_write (hv : P.Valid) (s : Store 42) (i : Fin 42) (x : ZMod P.q) :
    atQ P (Function.update s i (qw P x)) i x := by
  haveI := Schnorr.fact_q hv
  simp [atQ,qw,ModArith.toBits_lt_val ((ZMod.val_lt x).trans (q_lt_W hv))]

theorem mul_step (hv : P.Valid) (s : Store 42) (B : Blank19 s) (C : Consts P s)
    (m : Fin 20 → Fin 42) (hi : Function.Injective m) (hs : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (m i).val)
    (hm : m 3 = 3) (x y : ZMod P.q) (hx : atQ P s (m 1) x) (hy : atQ P s (m 2) y) :
    run (map m ModArith.mulModP) s = Function.update s (m 0) (qw P (x*y)) := by
  haveI := Schnorr.fact_q hv
  rw [run_mulq hv hi hs hm _ B C hx.1 (hx.2 ▸ ZMod.val_lt x),hx.2,hy.2,qw,ZMod.val_mul]

theorem add_step (hv : P.Valid) (s : Store 42) (B : Blank19 s) (C : Consts P s)
    (m : Fin 13 → Fin 42) (hi : Function.Injective m) (hs : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (m i).val)
    (hm : m 3 = 3) (x y : ZMod P.q) (hx : atQ P s (m 1) x) (hy : atQ P s (m 2) y) :
    run (map m ModArith.addModP) s = Function.update s (m 0) (qw P (x+y)) := by
  haveI := Schnorr.fact_q hv
  rw [run_addq hv hi hs hm _ B C hx.1 hy.1 (hx.2 ▸ ZMod.val_lt x) (hy.2 ▸ ZMod.val_lt y),hx.2,hy.2,qw,ZMod.val_add]

theorem inv_step (hv : P.Valid) (s : Store 42) (B : Blank19 s) (C : Consts P s)
    (m : Fin 28 → Fin 42) (hi : Function.Injective m) (hs : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (m i).val)
    (hm : m 3 = 3) (he : m 2 = 8) (ho : m 4 = 4) (x : ZMod P.q) (hx : atQ P s (m 1) x) (hn : x ≠ 0) :
    run (map m ModArith.powModP) s = Function.update s (m 0) (qw P x⁻¹) := by
  haveI := Schnorr.fact_q hv
  rw [run_pow hi hs _ B P.q (by rw [hm,C.h3,DHImpl.val_Qw hv]) (by rw [hm,C.h3]; simp)
    (two_q_le hv) hx.1 (by rw [ho,C.h4]; simp) (hx.2 ▸ ZMod.val_lt x)
    (by rw [ho,C.h4,DHImpl.val_ONEw hv]; exact hv.2.1.one_lt)]
  rw [ho,he,C.h4,C.h8,hx.2,DHImpl.val_ONEw hv,val_QM2w hv,one_mul,qw,← fermat_inv hn,
    ← ZMod.val_natCast, Nat.cast_pow,ZMod.natCast_zmod_val]

theorem minus_one (hv : P.Valid) (s : Store 42) (C : Consts P s) : atQ P s 7 (-1) := by
  haveI := Schnorr.fact_q hv
  refine ⟨by simp [C.h7,QM1w],?_⟩
  rw [C.h7,val_QM1w hv,← cast_qm1 _ hv.2.1.one_lt.le,ZMod.val_natCast,Nat.mod_eq_of_lt (by have := hv.2.1.pos; omega)]

theorem padded (hv : P.Valid) (x : ZMod P.q) (s : Store 42) (i : Fin 42)
    (h : s i = Schnorr.sc P x.val ++ pad P (Sw P)) : atQ P s i x := by
  haveI := Schnorr.fact_q hv
  exact ⟨h ▸ length_pad_app (length_sc _) (Sw_lt_W hv).le, by rw [h,val_pad_app,val_sc hv (ZMod.val_lt _)]⟩

theorem challenge_at (hv : P.Valid) (hq : 2^p.chalLen ≤ P.q) (s : Store 42) (i : Fin 42)
    (c : List Bool) (hc : SigmaProtocol.IsChal p c) (h : s i = c ++ pad P p.chalLen) :
    atQ P s i (LinearSigma.challenge P.q c) := by
  have hlt : val c < P.q := (val_lt c).trans_le (hc ▸ hq)
  exact ⟨h ▸ length_pad_app hc (chal_lt_W p hv hq).le, by
    simp [h,val_pad_app,LinearSigma.challenge,cval_eq_val,ZMod.val_natCast,Nat.mod_eq_of_lt hlt]⟩

def mulAC : Fin 20 → Fin 42 := ![16,10,14,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
theorem mulAC_inj : Function.Injective mulAC := by decide
theorem mulAC_clean : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (mulAC i).val := by decide
def addA : Fin 13 → Fin 42 := ![17,12,16,3,19,20,21,22,23,24,25,26,27]
theorem addA_inj : Function.Injective addA := by decide
theorem addA_clean : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (addA i).val := by decide
def mulBC : Fin 20 → Fin 42 := ![16,11,14,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
theorem mulBC_inj : Function.Injective mulBC := by decide
theorem mulBC_clean : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (mulBC i).val := by decide
def addB : Fin 13 → Fin 42 := ![12,13,16,3,19,20,21,22,23,24,25,26,27]
theorem addB_inj : Function.Injective addB := by decide
theorem addB_clean : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (addB i).val := by decide
def negD : Fin 20 → Fin 42 := ![16,7,15,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
theorem negD_inj : Function.Injective negD := by decide
theorem negD_clean : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (negD i).val := by decide
def delta : Fin 13 → Fin 42 := ![17,14,16,3,19,20,21,22,23,24,25,26,27]
theorem delta_inj : Function.Injective delta := by decide
theorem delta_clean : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (delta i).val := by decide
def invert : Fin 28 → Fin 42 := ![18,17,8,3,4,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
theorem invert_inj : Function.Injective invert := by decide
theorem invert_clean : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (invert i).val := by decide
def negA : Fin 20 → Fin 42 := ![17,7,12,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
theorem negA_inj : Function.Injective negA := by decide
theorem negA_clean : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (negA i).val := by decide
def subA : Fin 13 → Fin 42 := ![16,10,17,3,19,20,21,22,23,24,25,26,27]
theorem subA_inj : Function.Injective subA := by decide
theorem subA_clean : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (subA i).val := by decide
def scaleA : Fin 20 → Fin 42 := ![17,16,18,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
theorem scaleA_inj : Function.Injective scaleA := by decide
theorem scaleA_clean : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (scaleA i).val := by decide
def negB : Fin 20 → Fin 42 := ![16,7,13,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
theorem negB_inj : Function.Injective negB := by decide
theorem negB_clean : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (negB i).val := by decide
def subB : Fin 13 → Fin 42 := ![13,11,16,3,19,20,21,22,23,24,25,26,27]
theorem subB_inj : Function.Injective subB := by decide
theorem subB_clean : ∀ i : Fin 13, 4 ≤ i.val → 19 ≤ (subB i).val := by decide
def scaleB : Fin 20 → Fin 42 := ![12,13,18,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
theorem scaleB_inj : Function.Injective scaleB := by decide
theorem scaleB_clean : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (scaleB i).val := by decide

def coreResp : Prog 42 :=
  map mulAC ModArith.mulModP ⨾
  map addA ModArith.addModP ⨾
  map mulBC ModArith.mulModP ⨾
  map addB ModArith.addModP

theorem run_coreResp (hv : P.Valid) (s : Store 42) (hb : Blank19 s) (hc : Consts P s)
    (a b u v c : ZMod P.q)
    (h10 : atQ P s 10 a) (h11 : atQ P s 11 b) (h12 : atQ P s 12 u) (h13 : atQ P s 13 v) (h14 : atQ P s 14 c) :
    let S := run coreResp s
    S 17 = qw P (u+a*c) ∧ S 12 = qw P (v+b*c) ∧ S 1 = s 1 := by
  intro S
  simp only [S,coreResp,run_seq]
  have run_mulAC := mul_step hv s hb hc mulAC mulAC_inj mulAC_clean rfl a c (by change atQ P s 10 _; simpa only [atQ] using h10) (by change atQ P s 14 _; simpa only [atQ] using h14)
  rw [run_mulAC]
  simp only [show mulAC 0 = 16 from rfl]
  let s1 := Function.update s (16 : Fin 42) (qw P (a*c))
  have hb1 : Blank19 s1 := hb.update (by decide) _
  have hc1 : Consts P s1 := hc.update (by decide) _
  have v1 : atQ P s1 16 (a*c) := at_write hv _ _ _
  have run_addA := add_step hv s1 hb1 hc1 addA addA_inj addA_clean rfl u (a*c) (by change atQ P s1 12 _; simpa [s1, atQ] using h12) (by change atQ P s1 16 _; simpa only [atQ] using v1)
  rw [run_addA]
  simp only [show addA 0 = 17 from rfl]
  let s2 := Function.update s1 (17 : Fin 42) (qw P (u+(a*c)))
  have hb2 : Blank19 s2 := hb1.update (by decide) _
  have hc2 : Consts P s2 := hc1.update (by decide) _
  have v2 : atQ P s2 17 (u+(a*c)) := at_write hv _ _ _
  have run_mulBC := mul_step hv s2 hb2 hc2 mulBC mulBC_inj mulBC_clean rfl b c (by change atQ P s2 11 _; simpa [s2, s1, atQ] using h11) (by change atQ P s2 14 _; simpa [s2, s1, atQ] using h14)
  rw [run_mulBC]
  simp only [show mulBC 0 = 16 from rfl]
  let s3 := Function.update s2 (16 : Fin 42) (qw P (b*c))
  have hb3 : Blank19 s3 := hb2.update (by decide) _
  have hc3 : Consts P s3 := hc2.update (by decide) _
  have v3 : atQ P s3 16 (b*c) := at_write hv _ _ _
  have run_addB := add_step hv s3 hb3 hc3 addB addB_inj addB_clean rfl v (b*c) (by change atQ P s3 13 _; simpa [s3, s2, s1, atQ] using h13) (by change atQ P s3 16 _; simpa only [atQ] using v3)
  rw [run_addB]
  simp only [show addB 0 = 12 from rfl]
  let s4 := Function.update s3 (12 : Fin 42) (qw P (v+(b*c)))
  simp [s4,s3,s2,s1,sub_eq_add_neg]


def coreExt : Prog 42 :=
  map negD ModArith.mulModP ⨾
  map delta ModArith.addModP ⨾
  map invert ModArith.powModP ⨾
  map negA ModArith.mulModP ⨾
  map subA ModArith.addModP ⨾
  map scaleA ModArith.mulModP ⨾
  map negB ModArith.mulModP ⨾
  map subB ModArith.addModP ⨾
  map scaleB ModArith.mulModP

theorem run_coreExt (hv : P.Valid) (s : Store 42) (hb : Blank19 s) (hc : Consts P s)
    (a b u v c d : ZMod P.q)
    (h10 : atQ P s 10 a) (h11 : atQ P s 11 b) (h12 : atQ P s 12 u) (h13 : atQ P s 13 v) (h14 : atQ P s 14 c) (h15 : atQ P s 15 d)
    (hn : c-d ≠ 0) :
    let S := run coreExt s
    S 17 = qw P ((a-u)*(c-d)⁻¹) ∧ S 12 = qw P ((b-v)*(c-d)⁻¹) ∧ S 1 = s 1 := by
  intro S
  simp only [S,coreExt,run_seq]
  have run_negD := mul_step hv s hb hc negD negD_inj negD_clean rfl (-1) d (by change atQ P s 7 _; simpa only [atQ] using minus_one hv s hc) (by change atQ P s 15 _; simpa only [atQ] using h15)
  rw [run_negD]
  simp only [show negD 0 = 16 from rfl]
  let s1 := Function.update s (16 : Fin 42) (qw P ((-1)*d))
  have hb1 : Blank19 s1 := hb.update (by decide) _
  have hc1 : Consts P s1 := hc.update (by decide) _
  have v1 : atQ P s1 16 ((-1)*d) := at_write hv _ _ _
  have run_delta := add_step hv s1 hb1 hc1 delta delta_inj delta_clean rfl c ((-1)*d) (by change atQ P s1 14 _; simpa [s1, atQ] using h14) (by change atQ P s1 16 _; simpa only [atQ] using v1)
  rw [run_delta]
  simp only [show delta 0 = 17 from rfl]
  let s2 := Function.update s1 (17 : Fin 42) (qw P (c+((-1)*d)))
  have hb2 : Blank19 s2 := hb1.update (by decide) _
  have hc2 : Consts P s2 := hc1.update (by decide) _
  have v2 : atQ P s2 17 (c+((-1)*d)) := at_write hv _ _ _
  have run_invert := inv_step hv s2 hb2 hc2 invert invert_inj invert_clean rfl rfl rfl (c+((-1)*d)) (by change atQ P s2 17 _; simpa only [atQ] using v2) (by simpa [sub_eq_add_neg] using hn)
  rw [run_invert]
  simp only [show invert 0 = 18 from rfl]
  let s3 := Function.update s2 (18 : Fin 42) (qw P ((c+((-1)*d))⁻¹))
  have hb3 : Blank19 s3 := hb2.update (by decide) _
  have hc3 : Consts P s3 := hc2.update (by decide) _
  have v3 : atQ P s3 18 ((c+((-1)*d))⁻¹) := at_write hv _ _ _
  have run_negA := mul_step hv s3 hb3 hc3 negA negA_inj negA_clean rfl (-1) u (by change atQ P s3 7 _; simpa [s3, s2, s1, atQ] using minus_one hv s hc) (by change atQ P s3 12 _; simpa [s3, s2, s1, atQ] using h12)
  rw [run_negA]
  simp only [show negA 0 = 17 from rfl]
  let s4 := Function.update s3 (17 : Fin 42) (qw P ((-1)*u))
  have hb4 : Blank19 s4 := hb3.update (by decide) _
  have hc4 : Consts P s4 := hc3.update (by decide) _
  have v4 : atQ P s4 17 ((-1)*u) := at_write hv _ _ _
  have run_subA := add_step hv s4 hb4 hc4 subA subA_inj subA_clean rfl a ((-1)*u) (by change atQ P s4 10 _; simpa [s4, s3, s2, s1, atQ] using h10) (by change atQ P s4 17 _; simpa only [atQ] using v4)
  rw [run_subA]
  simp only [show subA 0 = 16 from rfl]
  let s5 := Function.update s4 (16 : Fin 42) (qw P (a+((-1)*u)))
  have hb5 : Blank19 s5 := hb4.update (by decide) _
  have hc5 : Consts P s5 := hc4.update (by decide) _
  have v5 : atQ P s5 16 (a+((-1)*u)) := at_write hv _ _ _
  have run_scaleA := mul_step hv s5 hb5 hc5 scaleA scaleA_inj scaleA_clean rfl (a+((-1)*u)) ((c+((-1)*d))⁻¹) (by change atQ P s5 16 _; simpa only [atQ] using v5) (by change atQ P s5 18 _; simpa [s5, s4, atQ] using v3)
  rw [run_scaleA]
  simp only [show scaleA 0 = 17 from rfl]
  let s6 := Function.update s5 (17 : Fin 42) (qw P ((a+((-1)*u))*((c+((-1)*d))⁻¹)))
  have hb6 : Blank19 s6 := hb5.update (by decide) _
  have hc6 : Consts P s6 := hc5.update (by decide) _
  have v6 : atQ P s6 17 ((a+((-1)*u))*((c+((-1)*d))⁻¹)) := at_write hv _ _ _
  have run_negB := mul_step hv s6 hb6 hc6 negB negB_inj negB_clean rfl (-1) v (by change atQ P s6 7 _; simpa [s6, s5, s4, s3, s2, s1, atQ] using minus_one hv s hc) (by change atQ P s6 13 _; simpa [s6, s5, s4, s3, s2, s1, atQ] using h13)
  rw [run_negB]
  simp only [show negB 0 = 16 from rfl]
  let s7 := Function.update s6 (16 : Fin 42) (qw P ((-1)*v))
  have hb7 : Blank19 s7 := hb6.update (by decide) _
  have hc7 : Consts P s7 := hc6.update (by decide) _
  have v7 : atQ P s7 16 ((-1)*v) := at_write hv _ _ _
  have run_subB := add_step hv s7 hb7 hc7 subB subB_inj subB_clean rfl b ((-1)*v) (by change atQ P s7 11 _; simpa [s7, s6, s5, s4, s3, s2, s1, atQ] using h11) (by change atQ P s7 16 _; simpa only [atQ] using v7)
  rw [run_subB]
  simp only [show subB 0 = 13 from rfl]
  let s8 := Function.update s7 (13 : Fin 42) (qw P (b+((-1)*v)))
  have hb8 : Blank19 s8 := hb7.update (by decide) _
  have hc8 : Consts P s8 := hc7.update (by decide) _
  have v8 : atQ P s8 13 (b+((-1)*v)) := at_write hv _ _ _
  have run_scaleB := mul_step hv s8 hb8 hc8 scaleB scaleB_inj scaleB_clean rfl (b+((-1)*v)) ((c+((-1)*d))⁻¹) (by change atQ P s8 13 _; simpa only [atQ] using v8) (by change atQ P s8 18 _; simpa [s8, s7, s6, s5, s4, atQ] using v3)
  rw [run_scaleB]
  simp only [show scaleB 0 = 12 from rfl]
  let s9 := Function.update s8 (12 : Fin 42) (qw P ((b+((-1)*v))*((c+((-1)*d))⁻¹)))
  simp [s9,s8,s7,s6,s5,s4,s3,s2,s1,sub_eq_add_neg]

variable (P)
def readPair (r i j : Fin 42) : Prog 42 :=
  unframeN i r (Sw P) ⨾ emitW i (pad P (Sw P)) ⨾ unframeN j r (Sw P) ⨾ emitW j (pad P (Sw P))

def setupResp (H : List Bool) : Prog 42 :=
  setupC P ⨾ dropN 0 (prefixLen P p H) ⨾ rd 17 (Commit.pairLen P) [] ⨾ dropN 0 (2*P.width+1) ⨾
  rd 18 (Commit.pairLen P) [] ⨾ rd 14 p.chalLen (pad P p.chalLen) ⨾ readPair P 17 10 11 ⨾ readPair P 18 12 13

def setupExt (H : List Bool) : Prog 42 :=
  setupC P ⨾ dropN 0 (prefixLen P p H) ⨾ dropN 0 (4*P.width+2) ⨾ rd 14 p.chalLen (pad P p.chalLen) ⨾
  rd 17 (Commit.pairLen P) [] ⨾ rd 15 p.chalLen (pad P p.chalLen) ⨾ rd 18 (Commit.pairLen P) [] ⨾
  readPair P 17 10 11 ⨾ readPair P 18 12 13

def post : Prog 42 := .prim (.clear 18) ⨾ outG 18 17 (Sw P) ⨾ outG 18 12 (Sw P) ⨾ outG 1 18 (Commit.pairLen P)
def cap (H : List Bool) := prefixLen P p H + 4*Commit.pairLen P + 4*P.width + 4*p.chalLen+10

theorem shapeResp (H : List Bool) : Shape 0 (setupResp P p H) coreResp (post P) (1+pcount (setupResp P p H)) (pcount (post P)) where
  lf_setup := by
    unfold setupResp readPair
    repeat' first | exact lf_setupC _ | exact DHM.lf_emitW _ _ | exact lf_dropN' _ | exact lf_rd _ _ _ | exact lf_unframeN _ _ _ | constructor
  cf_setup := by
    unfold setupResp readPair
    repeat' first | exact cf_setupC _ | exact cf_emitW _ _ | exact cf_dropN _ | exact cf_rd _ _ _ | exact cf_unframeN _ _ _ | apply cf_seq
  wf_setup := by
    unfold setupResp readPair
    repeat' first | exact wf_setupC _ | exact wf_emitW _ _ | exact wf_dropN _ _ | exact wf_rd _ _ _ | exact wf_unframeN _ _ _ | constructor
  ng_core := rfl
  wf_core := ⟨WF.map mulAC_inj ModArith.wf_mulModP,
    WF.map addA_inj ModArith.wf_addModP,
    WF.map mulBC_inj ModArith.wf_mulModP,
    WF.map addB_inj ModArith.wf_addModP⟩
  tbC_core := by simp only [coreResp,tbC,Prog.tbC_map,ModArith.tbC_mulModP,tbC_addModP,ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreResp,tbD,Prog.tbD_map,ModArith.tbD_mulModP,tbD_addModP,ModArith.tbD_powModP]; omega
  lf_post := ⟨trivial,lf_outG _ _ _,lf_outG _ _ _,lf_outG _ _ _⟩
  cf_post := cf_seq (cf_prim _) (cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_outG _ _ _)))
  wf_post := ⟨trivial,wf_outG _ _ _,wf_outG _ _ _,wf_outG _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machineResp (H : List Bool) := machB 0 (setupResp P p H) coreResp (post P) (cap P p H)

theorem cost_Resp (hv : P.Valid) (H : List Bool) (hH : H.length = P.width) :
    (machineResp P p H).cost ≤ (8018*480^4 + 1038*3^42*130000^2)*(P.width+p.secBits+p.chalLen+1)^4 := by
  let X := P.width+p.secBits+p.chalLen+1
  have ha := len_pad P (Sw P)
  have hb := len_pad P p.chalLen
  have hs := Sw_le hv
  have hA : 1+pcount (setupResp P p H) ≤ 240*X := by
    simp only [setupResp,readPair,pcount,pcount_setupC,DHM.pcount_emitW,DHM.pcount_unframeN,pcount_rd,
      DHM.pcount_dropN,List.length_nil,prefix_eq P p hH,Commit.pairLen,X]; omega
  have hB : pcount (post P) ≤ 40*X := by simp only [post,pcount,pcount_outG,Commit.pairLen,X]; omega
  have hn : cap P p H ≤ 150*X := by simp [cap,prefix_eq P p hH,Commit.pairLen,X]; omega
  have hh := shapeResp P p H
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hsize : coreResp.size ≤ 90000 := by
    simp only [coreResp,Prog.size,Prog.size_map,(ModArith.bounds_mulModP 0).2.2,
      (ModArith.bounds_addModP 0).2.2,(ModArith.bounds_powModP 0).2.2]; omega
  have ht := (time_machB_le hh (cap P p H)).trans (clockB_le (Y := 480*X) (by omega))
  have hr := size_mprog_le hh
  have hZ := SchnorrM.descLen_le (S := (mprog 0 (setupResp P p H) coreResp (post P)).size + (cap P p H + 3) + 2)
    (Z := 130000*X) (by omega)
  rw [← descLen_machB] at hZ
  have hpow : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  unfold machineResp Machine.cost
  apply (add_le_add ht hZ).trans
  change _ ≤ _ * X^4
  rw [mul_pow,mul_pow]; nlinarith only [hpow]


theorem shapeExt (H : List Bool) : Shape 0 (setupExt P p H) coreExt (post P) (1+pcount (setupExt P p H)) (pcount (post P)) where
  lf_setup := by
    unfold setupExt readPair
    repeat' first | exact lf_setupC _ | exact DHM.lf_emitW _ _ | exact lf_dropN' _ | exact lf_rd _ _ _ | exact lf_unframeN _ _ _ | constructor
  cf_setup := by
    unfold setupExt readPair
    repeat' first | exact cf_setupC _ | exact cf_emitW _ _ | exact cf_dropN _ | exact cf_rd _ _ _ | exact cf_unframeN _ _ _ | apply cf_seq
  wf_setup := by
    unfold setupExt readPair
    repeat' first | exact wf_setupC _ | exact wf_emitW _ _ | exact wf_dropN _ _ | exact wf_rd _ _ _ | exact wf_unframeN _ _ _ | constructor
  ng_core := rfl
  wf_core := ⟨WF.map negD_inj ModArith.wf_mulModP,
    WF.map delta_inj ModArith.wf_addModP,
    WF.map invert_inj ModArith.wf_powModP,
    WF.map negA_inj ModArith.wf_mulModP,
    WF.map subA_inj ModArith.wf_addModP,
    WF.map scaleA_inj ModArith.wf_mulModP,
    WF.map negB_inj ModArith.wf_mulModP,
    WF.map subB_inj ModArith.wf_addModP,
    WF.map scaleB_inj ModArith.wf_mulModP⟩
  tbC_core := by simp only [coreExt,tbC,Prog.tbC_map,ModArith.tbC_mulModP,tbC_addModP,ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreExt,tbD,Prog.tbD_map,ModArith.tbD_mulModP,tbD_addModP,ModArith.tbD_powModP]; omega
  lf_post := ⟨trivial,lf_outG _ _ _,lf_outG _ _ _,lf_outG _ _ _⟩
  cf_post := cf_seq (cf_prim _) (cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_outG _ _ _)))
  wf_post := ⟨trivial,wf_outG _ _ _,wf_outG _ _ _,wf_outG _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machineExt (H : List Bool) := machB 0 (setupExt P p H) coreExt (post P) (cap P p H)

theorem cost_Ext (hv : P.Valid) (H : List Bool) (hH : H.length = P.width) :
    (machineExt P p H).cost ≤ (8018*480^4 + 1038*3^42*130000^2)*(P.width+p.secBits+p.chalLen+1)^4 := by
  let X := P.width+p.secBits+p.chalLen+1
  have ha := len_pad P (Sw P)
  have hb := len_pad P p.chalLen
  have hs := Sw_le hv
  have hA : 1+pcount (setupExt P p H) ≤ 240*X := by
    simp only [setupExt,readPair,pcount,pcount_setupC,DHM.pcount_emitW,DHM.pcount_unframeN,pcount_rd,
      DHM.pcount_dropN,List.length_nil,prefix_eq P p hH,Commit.pairLen,X]; omega
  have hB : pcount (post P) ≤ 40*X := by simp only [post,pcount,pcount_outG,Commit.pairLen,X]; omega
  have hn : cap P p H ≤ 150*X := by simp [cap,prefix_eq P p hH,Commit.pairLen,X]; omega
  have hh := shapeExt P p H
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hsize : coreExt.size ≤ 90000 := by
    simp only [coreExt,Prog.size,Prog.size_map,(ModArith.bounds_mulModP 0).2.2,
      (ModArith.bounds_addModP 0).2.2,(ModArith.bounds_powModP 0).2.2]; omega
  have ht := (time_machB_le hh (cap P p H)).trans (clockB_le (Y := 480*X) (by omega))
  have hr := size_mprog_le hh
  have hZ := SchnorrM.descLen_le (S := (mprog 0 (setupExt P p H) coreExt (post P)).size + (cap P p H + 3) + 2)
    (Z := 130000*X) (by omega)
  rw [← descLen_machB] at hZ
  have hpow : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  unfold machineExt Machine.cost
  apply (add_le_add ht hZ).trans
  change _ ≤ _ * X^4
  rw [mul_pow,mul_pow]; nlinarith only [hpow]

end Foundations.Okamoto.Scalar
