import Definitions.Def_Foundations_Impl_ChaumPedersen_Sim

/-! # Okamoto simulation with independent scalar draws
The machine uses the public second base and the encoded statement in its
modular exponentiations. The common arithmetic stage also serves verification.
-/
namespace Foundations.Okamoto.Sim
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM ElGamalM.ElG NumberKit
open ChaumPedersen.Sim (gw group_step negMap neg_inj neg_scratch)
variable (P : ZpParams) (p : SigmaProtocol.Params)

def paramWord (H : List Bool) := encodeTuple [unary p.secBits,unary p.chalLen,encodeTuple [(Schnorr.rel P).desc,H]]
def prefixLen (H : List Bool) := (MultiTapeTM.frame (paramWord P p H)).length

theorem prefix_eq {H : List Bool} (hh : H.length = P.width) :
    prefixLen P p H = 4*p.secBits+4*p.chalLen+56*P.width+39 := by
  simp [prefixLen,paramWord,Schnorr.rel,Prog.encodeTuple_cons,Prog.encodeTuple_nil,unary,DLog.bitsLE,hh]; ring

def setupS (H : List Bool) (t : ℕ) : Prog 42 :=
  Commit.setup P t H ⨾ dropN 0 (prefixLen P p H) ⨾ rd 15 P.width [false] ⨾ .prim (.clear 12) ⨾ rd 12 p.chalLen []

def yPow : Fin 28 → Fin 42 := ![12,15,17,5,14,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
theorem yPow_inj : Function.Injective yPow := by decide
theorem yPow_scratch : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (yPow i).val := by decide
def core : Prog 42 := Commit.core ⨾ map negMap ModArith.mulModP ⨾ map yPow ModArith.powModP
def postS : Prog 42 := .prim (.copy 14 12) ⨾ Commit.post P
def limit (H : List Bool) := prefixLen P p H + 2*P.width+2*p.chalLen+2
def A (H : List Bool) (t : ℕ) := 3*(t+t)+1+pcount (setupS P p H t)
def B := pcount (postS P)

theorem shapeS (H : List Bool) (t : ℕ) : Shape (t+t) (setupS P p H t) core (postS P) (A P p H t) (B P) where
  lf_setup := ⟨(Commit.shape P t H).lf_setup,lf_dropN' _,lf_rd _ _ _,trivial,lf_rd _ _ _⟩
  cf_setup := cf_seq (Commit.shape P t H).cf_setup (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_prim _) (cf_rd _ _ _))))
  wf_setup := ⟨(Commit.shape P t H).wf_setup,wf_dropN _ _,wf_rd _ _ _,trivial,wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨(Commit.shape P t H).wf_core,WF.map neg_inj ModArith.wf_mulModP,WF.map yPow_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [core,Commit.core,coreP1,tbC,Prog.tbC_map,ModArith.tbC_mulModP,ModArith.tbC_powModP]; omega
  tbD_core := by simp only [core,Commit.core,coreP1,tbD,Prog.tbD_map,ModArith.tbD_mulModP,ModArith.tbD_powModP]; omega
  lf_post := ⟨trivial,(Commit.shape P t H).lf_post⟩
  cf_post := cf_seq (cf_prim _) (Commit.shape P t H).cf_post
  wf_post := ⟨trivial,(Commit.shape P t H).wf_post⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machineS (H : List Bool) (t : ℕ) := machB (t+t) (setupS P p H t) core (postS P) (limit P p H)

variable {P}

theorem arith (hv : P.Valid) (h y : ZMod P.q) (s : Store 42) (hb : Blank19 s) (hc : Consts P s)
    (hh : s 17 = P.elt h.val ++ [false]) (hy : s 15 = P.elt y.val ++ [false]) :
    let a : ZMod P.q := val (s 2)
    let b : ZMod P.q := val (s 16)
    let d := LinearSigma.challenge P.q (s 12)
    let S := run core s
    S 12 = gw P (a+h*b-y*d) ∧ S 10 = toBits (DHImpl.W P) a.val ∧ S 13 = toBits (DHImpl.W P) b.val ∧
      S 18 = s 18 ∧ S 1 = s 1 ∧ S 0 = s 0 := by
  intro a b d S
  haveI := Schnorr.fact_q hv
  have hq := hv.2.1.one_lt
  let s₁ := Function.update (Function.update (Function.update (Function.update s 10 (toBits (DHImpl.W P) a.val))
    11 (gw P a)) 13 (toBits (DHImpl.W P) b.val)) 14 (gw P (a+h*b))
  have e₁ : run Commit.core s = s₁ := by
    rw [Commit.core_run hv h _ hb hc hh]
    have e := Commit.encoding hv h a b
    rw [ChaumPedersen.Commit.group_eq, DHImpl.elt_eq] at e
    have f := congrArg val e
    rw [ModArith.toBits_lt_val ((Nat.mod_lt _ hv.1.pos).trans (DHImpl.valid_facts hv).2.2.2),
      ModArith.toBits_lt_val ((Nat.mod_lt _ hv.1.pos).trans (DHImpl.valid_facts hv).2.2.2)] at f
    simp only [s₁,gw,f,a,b,ZMod.val_natCast]
  dsimp only [S,core,run_seq]
  rw [e₁]
  have hb₁ : Blank19 s₁ := (((hb.update (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _
  have hc₁ : Consts P s₁ := (((hc.update (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _
  rw [run_mulq hv neg_inj neg_scratch rfl s₁ hb₁ hc₁ (by change (s₁ 7).length = _; simp [hc₁.h7,QM1w])
    (by change val (s₁ 7) < _; rw [hc₁.h7,val_QM1w hv]; omega)]
  have ed : (-d).val = (P.q-1)*val (s 12) % P.q := by
    have e : -d = ((P.q-1 : ℕ) : ZMod P.q) * (val (s 12) : ZMod P.q) := by
      rw [cast_qm1 _ (by omega),neg_one_mul]; simp [d,LinearSigma.challenge,cval_eq_val]
    rw [e,← Nat.cast_mul,ZMod.val_natCast]
  simp only [show negMap 0 = 17 from rfl,show negMap 1 = 7 from rfl,show negMap 2 = 12 from rfl,
    hc₁.h7,val_QM1w hv,show s₁ 12 = s 12 by simp [s₁],← ed]
  let s₂ := Function.update s₁ 17 (toBits (DHImpl.W P) (-d).val)
  have hb₂ : Blank19 s₂ := hb₁.update (by decide) _
  have hc₂ : Consts P s₂ := hc₁.update (by decide) _
  rw [group_step hv s₂ hb₂ hc₂ yPow yPow_inj yPow_scratch rfl (a+h*b) y (-d)
    (by change s₂ 14 = _; simp [s₂,s₁]) (by change s₂ 15 = _; simp [s₂,s₁,hy])
    (by change val (toBits _ _) = _; exact ModArith.toBits_lt_val ((ZMod.val_lt _).trans (q_lt_W hv)))]
  simp [show yPow 0 = 12 from rfl,s₁,s₂,sub_eq_add_neg]

theorem setup_run (h y : ZMod P.q) (t : ℕ) (c coins : List Bool) (hc : SigmaProtocol.IsChal p c) :
    let H := P.elt h.val
    let input := encodeTuple [paramWord P p H,P.elt y.val,c]
    let s := run (setupS P p H t) (Function.update (inputStore 0 input) 2 coins)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 2 = coins.take t ∧ s 16 = coins.drop t ∧
    s 17 = H ++ [false] ∧ s 18 = [] ∧ s 15 = P.elt y.val ++ [false] ∧ s 12 = c := by
  intro H input s
  have hI := init_setupC P input coins
  let s₀ := run (Commit.setup P t H) (Function.update (inputStore 0 input) 2 coins)
  obtain ⟨hb,hs,h1,h2,h16,h17,h18⟩ := Commit.setup_run (P := P) t H input coins
  have h0 : s₀ 0 = input := by simp [s₀,Commit.setup,run_seq,run_prim,Prim.apply,run_moveN (by decide : (12 : Fin 42) ≠ 2),run_emitW,hI.t0]
  have e15 : s₀ 15 = [] := by simp [s₀,Commit.setup,run_seq,run_prim,Prim.apply,run_moveN (by decide : (12 : Fin 42) ≠ 2),run_emitW,hI.blank 15 (by decide)]
  -- Tape 12 holds the first random block and must be cleared before reading the challenge.
  dsimp only [s,setupS,run_seq]
  rw [run_skip _ (paramWord P p H) (encodeTuple [P.elt y.val,c]) (h0.trans (frame_append _ _)) (prefixLen P p H) rfl]
  rw [run_rd (o := 15) (by decide) _ (P.elt y.val) (encodeTuple [c]) [false] (by simp [frame_append]) _ (ElGamalM.ElG.length_elt _)]
  simp only [run_prim,Prim.apply]
  rw [run_rd (o := 12) (by decide) _ c [] [] (by simp [frame_append,Prog.encodeTuple_nil]) _ hc]
  constructor
  · exact ((((hb.update (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _ |>.update (by decide) _
  constructor
  · constructor <;> simp [s₀,hs.h3,hs.h4,hs.h5,hs.h6,hs.h7,hs.h8,hs.h9]
  · simp [h1,h2,h16,h17,h18,e15,s₀] at *

theorem output (hv : P.Valid) (h y : ZMod P.q) (t : ℕ) (c coins : List Bool) (hc : SigmaProtocol.IsChal p c) :
    let H := P.elt h.val
    let a : ZMod P.q := val (coins.take t)
    let b : ZMod P.q := val (coins.drop t)
    let input := encodeTuple [paramWord P p H,P.elt y.val,c]
    run (postS P) (run core (run (setupS P p H t) (Function.update (inputStore 0 input) 2 coins))) 1 =
    encodeTuple [(model P hv h).vword (a+h*b-y*LinearSigma.challenge P.q c),(model P hv h).xword (a,b)] := by
  intro H a b input
  obtain ⟨hb,hs,h1,h2,h16,h17,h18,h15,h12⟩ := setup_run p h y t c coins hc
  obtain ⟨e12,e10,e13,e18,e1,_⟩ := arith hv h y _ hb hs h17 h15
  rw [h2,h16,h12] at e12
  rw [h2] at e10
  rw [h16] at e13
  have en := e18.trans h18
  have eo := e1.trans h1
  dsimp only [input,H]
  simp only [postS,Commit.post,run_seq,run_prim,Prim.apply]
  rw [run_outG (a := 14) (by decide) _ _ (by simp [e12,gw,DHImpl.W])]
  rw [run_outG (a := 10) (by decide) _ _ (by have := Sw_lt_W hv; simp [e10]; omega)]
  rw [run_outG (a := 13) (by decide) _ _ (by have := Sw_lt_W hv; simp [e13]; omega)]
  rw [run_outG (a := 18) (by decide) _ _ (by simp [en,e10,e13,take_Sw hv,Commit.pairLen]; omega)]
  change _ = encodeTuple [LinearSigma.groupWord P hv _,encodeTuple [Schnorr.sc P a.val,Schnorr.sc P b.val]]
  simp only [Function.update_apply]; norm_num
  rw [eo,en,e10,e13,e12]
  simp [a,b,ChaumPedersen.Commit.group_eq,gw,DHImpl.take_W,DHImpl.elt_eq,take_Sw hv,sc_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  rw [List.take_of_length_le (by simp [Commit.pairLen]; omega)]

theorem run_simulate (hv : P.Valid) (h y : ZMod P.q) (t : ℕ) (c : List Bool) (hc : SigmaProtocol.IsChal p c) :
    (machineS P p (P.elt h.val) t).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv h) p,(model P hv h).yword y,c]) =
    (drawPair P.q t).map fun r => encodeTuple [(model P hv h).vword
      ((model P hv h).linear y r - LinearSigma.challenge P.q c • y), (model P hv h).xword r] := by
  change (machB _ _ _ _ _).run (encodeTuple [paramWord P p (LinearSigma.groupWord P hv h),LinearSigma.groupWord P hv y,c]) = _
  simp only [ChaumPedersen.Commit.group_eq]
  rw [run_machB (shapeS P p _ t),List.take_of_length_le (by
    simp [limit,prefixLen,Prog.encodeTuple_cons,Prog.encodeTuple_nil,ElGamalM.ElG.length_elt,show c.length = p.chalLen from hc]; omega)]
  let F (a b : ZMod P.q) := encodeTuple [(model P hv h).vword (a+h*b-y*LinearSigma.challenge P.q c),(model P hv h).xword (a,b)]
  have hd : (BitString.uniformList t).map (fun c => (val c : ZMod P.q)) = LinearSigma.draw P.q t := by
    change (BitString.uniformList t).map ((fun n : ℕ => (n : ZMod P.q)) ∘ val) = _
    rw [← PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp,LinearSigma.draw]; rfl
  calc _ = (BitString.uniformList (t+t)).bind (fun cs => PMF.pure (F (val (cs.take t)) (val (cs.drop t)))) := by
             change (BitString.uniformList (t+t)).map _ = (BitString.uniformList (t+t)).map _
             congr 1; funext cs; exact output p hv h y t c cs hc
       _ = _ := by
         rw [BitString.uniformList_bind_split t t (fun a b => PMF.pure (F (val a) (val b)))]
         rw [drawPair,← hd,PMF.map_bind,PMF.bind_map]
         apply Schnorr.bind_congr_on_support
         intro a _
         simp only [Function.comp_apply,PMF.map_comp]
         change ((BitString.uniformList t).map _) = (BitString.uniformList t).map _
         congr 1; funext b
         simp [F,model,smul_eq_mul,mul_comm]

theorem cost_bound (hv : P.Valid) (H : List Bool) (t : ℕ) (hH : H.length = P.width) :
    (machineS P p H t).cost ≤ (8018*320^4+1038*3^42*115000^2)*(P.width+t+p.secBits+p.chalLen+1)^4 := by
  let X := P.width+t+p.secBits+p.chalLen+1
  have hs := Sw_le hv
  have ha : A P p H t ≤ 160*X := by
    simp only [A,setupS,Commit.setup,pcount,pcount_setupC,DHM.pcount_emitW,pcount_moveN,DHM.pcount_dropN,
      pcount_rd,List.length_nil,List.length_cons,List.length_append,hH,prefix_eq P p hH,X]; omega
  have hb : B P ≤ 50*X := by simp only [B,postS,Commit.post,pcount,pcount_outG,Commit.pairLen,X]; omega
  have hn : limit P p H ≤ 90*X := by simp [limit,prefix_eq P p hH,X]; omega
  have hh := shapeS P p H t
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hsize : core.size ≤ 90000 := by
    simp only [core,Commit.core,coreP1,Prog.size,Prog.size_map,(ModArith.bounds_mulModP 0).2.2,(ModArith.bounds_powModP 0).2.2]; omega
  have ht := (time_machB_le hh (limit P p H)).trans (clockB_le (Y := 320*X) (by omega))
  have hr := size_mprog_le hh
  have hZ := SchnorrM.descLen_le (S := (mprog (t+t) (setupS P p H t) core (postS P)).size + (limit P p H + 3) + 2)
    (Z := 115000*X) (by omega)
  rw [← descLen_machB] at hZ
  have hpow : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  unfold machineS Machine.cost
  apply (add_le_add ht hZ).trans
  change _ ≤ _ * X^4
  rw [mul_pow,mul_pow]; nlinarith only [hpow]

end Foundations.Okamoto.Sim
