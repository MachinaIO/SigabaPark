import Definitions.Def_Foundations_Impl_Okamoto
import Definitions.Def_Foundations_ElGamal_Machines

/-! # Okamoto's first prover machine (Figure 19.6)
Split the fair coins into independent blocks, reduce both modulo q and
compute g^a h^b. Only the public residue of the second base is embedded.
-/
namespace Foundations.Okamoto.Commit

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM.ElG NumberKit

variable (P : ZpParams) (t : ℕ)

def setup (H : List Bool) : Prog 42 :=
  setupC P ⨾ emitW 17 (H ++ [false]) ⨾ moveN 12 2 t ⨾ .prim (.copy 16 2) ⨾ .prim (.copy 2 12)

def red : Fin 20 → Fin 42 := ![13,4,16,3,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
def prodPow : Fin 28 → Fin 42 := ![14,17,13,5,11,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
theorem red_inj : Function.Injective red := by decide
theorem prodPow_inj : Function.Injective prodPow := by decide
theorem red_clean : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (red i).val := by decide
theorem prodPow_clean : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (prodPow i).val := by decide

def core : Prog 42 := coreP1 ⨾ map red ModArith.mulModP ⨾ map prodPow ModArith.powModP
def pairLen := 4 * Sw P + 2
def post : Prog 42 := outG 1 14 P.width ⨾ outG 18 10 (Sw P) ⨾ outG 18 13 (Sw P) ⨾ outG 1 18 (pairLen P)
def A (H : List Bool) := 3*(t+t)+1+pcount (setup P t H)
def B := pcount (post P)

theorem shape (H : List Bool) : Shape (t+t) (setup P t H) core (post P) (A P t H) (B P) where
  lf_setup := ⟨lf_setupC _, DHM.lf_emitW _ _, lf_moveN _ _ _, trivial,trivial⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (cf_emitW _ _) (cf_seq (coinFree_moveN _ _ _) (cf_seq (cf_prim _) (cf_prim _))))
  wf_setup := ⟨wf_setupC _, wf_emitW _ _, wf_moveN _ _ _, trivial,trivial⟩
  ng_core := rfl
  wf_core := ⟨⟨WF.map uZ_inj ModArith.wf_mulModP,WF.map uA1_inj ModArith.wf_powModP⟩,
    WF.map red_inj ModArith.wf_mulModP,WF.map prodPow_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [core,coreP1,tbC,Prog.tbC_map,ModArith.tbC_mulModP,ModArith.tbC_powModP]; omega
  tbD_core := by simp only [core,coreP1,tbD,Prog.tbD_map,ModArith.tbD_mulModP,ModArith.tbD_powModP]; omega
  lf_post := ⟨lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _⟩
  cf_post := cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_outG _ _ _)))
  wf_post := ⟨wf_outG _ _ _,wf_outG _ _ _,wf_outG _ _ _,wf_outG _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machine (H : List Bool) : Machine := machB (t+t) (setup P t H) core (post P) 0

variable {P}

theorem core_run (hv : P.Valid) (h : ZMod P.q) (s : Store 42) (hb : Blank19 s)
    (hc : Consts P s) (hh : s 17 = P.elt h.val ++ [false]) :
    let a := val (s 2) % P.q
    let b := val (s 16) % P.q
    let U := P.g ^ a % P.p
    run core s = Function.update (Function.update (Function.update (Function.update s 10
      (toBits (DHImpl.W P) a)) 11 (toBits (DHImpl.W P) U)) 13 (toBits (DHImpl.W P) b)) 14
        (toBits (DHImpl.W P) (U * (P.g ^ h.val % P.p)^b % P.p)) := by
  intro a b U
  have hp := hv.1.pos
  rw [core,run_seq,run_coreP1 hv _ hb hc,run_seq]
  let s₁ := Function.update (Function.update s 10 (toBits (DHImpl.W P) a)) 11 (toBits (DHImpl.W P) U)
  change run _ (run (map red ModArith.mulModP) s₁) = _
  have hb₁ : Blank19 s₁ := (hb.update (by decide) _).update (by decide) _
  have hc₁ : Consts P s₁ := (hc.update (by decide) _).update (by decide) _
  rw [run_mulq hv red_inj red_clean rfl s₁ hb₁ hc₁ (by change (s₁ 4).length = _; simp [hc₁.h4])
    (by change val (s₁ 4) < P.q; rw [hc₁.h4,DHImpl.val_ONEw hv]; exact hv.2.1.one_lt)]
  change run _ (Function.update s₁ 13 (toBits _ (val (s₁ 4) * val (s₁ 16) % P.q))) = _
  rw [hc₁.h4,DHImpl.val_ONEw hv,one_mul,show s₁ 16 = s 16 by simp [s₁]]
  let s₂ := Function.update s₁ 13 (toBits (DHImpl.W P) b)
  change run (map prodPow ModArith.powModP) s₂ = _
  have hb₂ := hb₁.update (j := 13) (by decide) (toBits (DHImpl.W P) b)
  have hc₂ : Consts P s₂ := hc₁.update (by decide) _
  have eg : s₂ 17 = P.elt h.val ++ [false] := by simp [s₂,s₁,hh]
  have eU : s₂ 11 = toBits (DHImpl.W P) U := by simp [s₂,s₁]
  have eB : s₂ 13 = toBits (DHImpl.W P) b := by simp [s₂]
  have hU : U < P.p := Nat.mod_lt _ hp
  have hbq : b < P.q := Nat.mod_lt _ hv.2.1.pos
  have vU : val (s₂ 11) = U := by rw [eU,ModArith.toBits_lt_val (hU.trans (DHImpl.p_lt_W hv))]
  have vB : val (s₂ 13) = b := by rw [eB,ModArith.toBits_lt_val (hbq.trans (q_lt_W hv))]
  have vG : val (s₂ 17) = P.g ^ h.val % P.p := by rw [eg,DHM.val_append_false,ElGamalM.ElG.val_elt hv]
  rw [run_pow prodPow_inj prodPow_clean s₂ hb₂ P.p (by change val (s₂ 5) = _; rw [hc₂.h5,DHImpl.val_Mw hv])
    (by change (s₂ 5).length = _; simp [hc₂.h5]) (DHImpl.two_p_le hv)
    (by change (s₂ 17).length = _; simp [eg,ElGamalM.ElG.length_elt,DHImpl.W])
    (by change (s₂ 11).length = _; simp [eU])
    (by change val (s₂ 17) < _; rw [vG]; exact Nat.mod_lt _ hp)
    (by change val (s₂ 11) < _; simpa [vU] using hU)]
  change Function.update s₂ 14 (toBits _ (val (s₂ 11) * val (s₂ 17) ^ val (s₂ 13) % P.p)) = _
  rw [vU,vG,vB]

theorem setup_run (H x coins : List Bool) :
    let s := run (setup P t H) (Function.update (inputStore 0 x) 2 coins)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 2 = coins.take t ∧ s 16 = coins.drop t ∧
      s 17 = H ++ [false] ∧ s 18 = [] := by
  intro s
  have hI := init_setupC P x coins
  simp only [s,setup,run_seq,run_emitW,run_moveN (by decide : (12 : Fin 42) ≠ 2),run_prim,Prim.apply]
  have hC := hI.consts
  constructor
  · exact (((((hI.blank19.update (by decide) _).update (by decide) _).update (by decide) _).update
        (by decide) _).update (by decide) _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [hC.h3,hC.h4,hC.h5,hC.h6,hC.h7,hC.h8,hC.h9]
  all_goals simp [hI.t1,hI.t2,hI.blank 12 (by decide),hI.blank 17 (by decide),hI.blank 18 (by decide)]

theorem encoding (hv : P.Valid) (h a b : ZMod P.q) :
    LinearSigma.groupWord P hv (a+h*b) = toBits P.width
      ((P.g ^ a.val % P.p) * (P.g ^ h.val % P.p)^b.val % P.p) := by
  haveI := Schnorr.fact_q hv
  change Schnorr.grp P (Schnorr.gen P ^ (a+h*b).val).val = _
  rw [ZMod.val_add,ZMod.val_mul,Schnorr.gen_pow_mod hv,pow_add,Schnorr.gen_pow_mod hv,pow_mul,
    grp_eq, ZMod.val_mul, val_gen_pow]
  rw [← pow_mul, val_gen_pow, pow_mul, Nat.mul_mod_mod]
  congr 1
  rw [Nat.mul_mod, Nat.mul_mod (P.g ^ a.val % P.p), ← Nat.pow_mod (P.g ^ h.val) b.val P.p]

theorem output (hv : P.Valid) (h : ZMod P.q) (x coins : List Bool) :
    let a : ZMod P.q := val (coins.take t)
    let b : ZMod P.q := val (coins.drop t)
    run (post P) (run core (run (setup P t (P.elt h.val)) (Function.update (inputStore 0 x) 2 coins))) 1 =
      encodeTuple [(model P hv h).vword (a+h*b),(model P hv h).xword (a,b)] := by
  intro a b
  obtain ⟨hb,hc,h1,h2,h16,h17,h18⟩ := setup_run (P := P) t (P.elt h.val) x coins
  rw [core_run hv h _ hb hc h17]
  simp only [h2,h16,post,run_seq]
  rw [run_outG (a := 14) (by decide) _ _ (by simp [DHImpl.W])]
  rw [run_outG (a := 10) (by decide) _ _ (by have := Sw_lt_W hv; simp; omega)]
  rw [run_outG (a := 13) (by decide) _ _ (by have := Sw_lt_W hv; simp; omega)]
  rw [run_outG (a := 18) (by decide) _ _ (by simp [h18,take_Sw hv,pairLen]; omega)]
  change _ = encodeTuple [LinearSigma.groupWord P hv (a+h*b),encodeTuple [Schnorr.sc P a.val,Schnorr.sc P b.val]]
  simp [encoding hv,h1,h18,DHImpl.take_W,take_Sw hv,sc_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil,
    a,b,ZMod.val_natCast]
  rw [List.take_of_length_le (by simp [pairLen]; omega)]

theorem run_commit (hv : P.Valid) (h : ZMod P.q) (x : List Bool) :
    (machine P t (P.elt h.val)).run x = (drawPair P.q t).map fun r =>
      encodeTuple [(model P hv h).vword ((model P hv h).linear 0 r),(model P hv h).xword r] := by
  rw [machine,run_machB (shape P t (P.elt h.val))]
  let F (a b : ZMod P.q) := encodeTuple [(model P hv h).vword (a+h*b),(model P hv h).xword (a,b)]
  have hd : (BitString.uniformList t).map (fun c => (val c : ZMod P.q)) = LinearSigma.draw P.q t := by
    change (BitString.uniformList t).map ((fun n : ℕ => (n : ZMod P.q)) ∘ val) = _
    rw [← PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp,LinearSigma.draw]
    rfl
  calc _ = (BitString.uniformList (t+t)).bind (fun c =>
             PMF.pure (F (val (c.take t)) (val (c.drop t)))) := by
             change (BitString.uniformList (t+t)).map _ = (BitString.uniformList (t+t)).map _
             congr 1
             funext c
             exact output t hv h _ c
       _ = _ := by
         rw [BitString.uniformList_bind_split t t (fun a b => PMF.pure (F (val a) (val b)))]
         rw [drawPair,← hd,PMF.map_bind,PMF.bind_map]
         apply Schnorr.bind_congr_on_support
         intro a _
         simp only [Function.comp_apply,PMF.map_comp]
         rfl

theorem cost_bound (hv : P.Valid) (H : List Bool) (hH : H.length = P.width) :
    (machine P t H).cost ≤ (8018 * 120^4 + 1038 * 3^42 * 71000^2) * (P.width+t+1)^4 := by
  let X := P.width+t+1
  have hS := Sw_le hv
  have ha : A P t H ≤ 40*X := by
    simp [A,setup,pcount,pcount_setupC,DHM.pcount_emitW,pcount_moveN,hH,X]; omega
  have hb : B P ≤ 40*X := by simp only [B,post,pcount,pcount_outG,pairLen,X]; omega
  have hsize : core.size ≤ 62000 := by
    simp only [core,coreP1,Prog.size,Prog.size_map,(ModArith.bounds_mulModP 0).2.2,
      (ModArith.bounds_powModP 0).2.2]; omega
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hm := mach_cost_le (shape P t H) hsize 0 (120*X) (71000*X) (by omega) (by omega)
  change _ ≤ _ * X^4
  have hh : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  calc _ ≤ _ := hm
       _ ≤ _ := by rw [mul_pow,mul_pow]; nlinarith only [hh]

end Foundations.Okamoto.Commit
