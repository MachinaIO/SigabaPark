import Definitions.Def_Foundations_Impl_ChaumPedersen
import Definitions.Def_Foundations_ElGamal_Machines

/-! # The Chaum–Pedersen first prover machine (Figure 19.7)
The bounded loader reads the statement, and the ModArith program raises both
bases to the same sampled scalar. Output is the framed commitment and prover state.
-/

namespace Foundations.ChaumPedersen.Commit

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM.ElG

variable (P : ZpParams) (p : SigmaProtocol.Params)

def stmtLen : ℕ := 10 * P.width + 6
def cmtLen : ℕ := 4 * P.width + 2
def skipLen : ℕ := Fpw P p + 2 * Sw P + 1
def nInC : ℕ := skipLen P p + 2 * stmtLen P + 1

def setup : Prog 42 :=
  setupC P ⨾ NumberKit.dropN 0 (skipLen P p) ⨾ rd 17 (stmtLen P) [] ⨾
    .prim (.copy 0 17) ⨾ rd 11 P.width [false]

def post : Prog 42 :=
  outG 18 13 P.width ⨾ outG 18 14 P.width ⨾ outG 1 18 (cmtLen P) ⨾ outG 1 10 (Sw P)

def A (t : ℕ) := 3*t + 1 + pcount (setup P p)
def B := pcount (post P)

theorem shape (t : ℕ) : Shape t (setup P p) coreA (post P) (A P p t) (B P) where
  lf_setup := ⟨lf_setupC _, lf_dropN' _, lf_rd _ _ _, trivial, lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_prim _) (cf_rd _ _ _))))
  wf_setup := ⟨wf_setupC _, NumberKit.wf_dropN _ _, wf_rd _ _ _, trivial, wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uZ_inj ModArith.wf_mulModP, WF.map uS1_inj ModArith.wf_powModP,
    WF.map uX_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreA,tbC,Prog.tbC_map,ModArith.tbC_mulModP,ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreA,tbD,Prog.tbD_map,ModArith.tbD_mulModP,ModArith.tbD_powModP]; omega
  lf_post := ⟨lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _⟩
  cf_post := cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_outG _ _ _)))
  wf_post := ⟨wf_outG _ _ _, wf_outG _ _ _, wf_outG _ _ _, wf_outG _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machine (t : ℕ) : Machine := machB t (setup P p) coreA (post P) (nInC P p)

variable {P}

theorem group_eq (hv : P.Valid) (x : ZMod P.q) : LinearSigma.groupWord P hv x = P.elt x.val :=
  (Schnorr.elt_eq P x.val).symm

theorem setup_run (hv : P.Valid) (x u v w : ZMod P.q) (coins : List Bool) :
    let y := (model P hv).yword (u,v,w)
    let input := encodeTuple [pw P p, (model P hv).xword x, y]
    let s := run (setup P p) (Function.update (inputStore 0 input) 2 coins)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 2 = coins ∧ s 11 = P.elt u.val ++ [false] ∧ s 18 = [] := by
  intro y input s
  let X := (model P hv).xword x
  have hx : X.length = Sw P := length_sc _
  have hy : y.length = stmtLen P := by
    change (encodeTuple [LinearSigma.groupWord P hv u, encodeTuple [LinearSigma.groupWord P hv v,
      LinearSigma.groupWord P hv w]]).length = _
    simp [group_eq, Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, ElGamalM.ElG.length_elt, stmtLen]
    omega
  have hI := init_setupC P input coins
  let s₀ := run (setupC P) (Function.update (inputStore 0 input) 2 coins)
  have hdrop : (s₀ 0).drop (skipLen P p) = encodeTuple [y] := by
    dsimp only [s₀]
    rw [hI.t0]
    change (MultiTapeTM.frame (pw P p) ++ (MultiTapeTM.frame X ++ encodeTuple [y])).drop _ = _
    rw [← List.append_assoc, show skipLen P p = (MultiTapeTM.frame (pw P p) ++ MultiTapeTM.frame X).length by
      simp [skipLen, List.length_append,  Prog.length_frame, hx, Fpw]; omega, List.drop_left]
  dsimp only [s₀] at hdrop
  simp only [s, setup, run_seq, NumberKit.run_dropN, hdrop]
  rw [run_rd (o := 17) (by decide) _ y [] [] (by simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]) _ hy]
  simp only [run_prim, Prim.apply, Function.update_self, hI.blank 17 (by decide), List.nil_append, List.append_nil]
  rw [run_rd (o := 11) (by decide) _ (P.elt u.val) _ [false] (by
    simp [hI.blank 17 (by decide)]
    change encodeTuple [_ , _] = _
    rw [Prog.encodeTuple_cons, group_eq]) _ (ElGamalM.ElG.length_elt _)]
  have hC := hI.consts
  refine ⟨?_, ?_, by simp [hI.t1], by simp [hI.t2], by simp [hI.blank 11 (by decide)],
    by simp [hI.blank 18 (by decide)]⟩
  · intro j hj
    have h₀ : j ≠ 0 := by rintro rfl; simp at hj
    have h₁ : j ≠ 11 := by rintro rfl; simp at hj
    have h₂ : j ≠ 17 := by rintro rfl; simp at hj
    simp [h₀,h₁,h₂,hI.blank j (by omega : 10 ≤ j.val)]
  · constructor <;> simp [hC.h3,hC.h4,hC.h5,hC.h6,hC.h7,hC.h8,hC.h9]

theorem output (hv : P.Valid) (x u v w : ZMod P.q) (coins : List Bool) :
    let y := (model P hv).yword (u,v,w)
    let input := encodeTuple [pw P p, (model P hv).xword x, y]
    let a : ZMod P.q := val coins
    run (post P) (run coreA (run (setup P p) (Function.update (inputStore 0 input) 2 coins))) 1 =
      encodeTuple [(model P hv).vword (a,u*a), (model P hv).xword a] := by
  intro y input a
  haveI := Schnorr.fact_q hv
  obtain ⟨hb,hc,h1,h2,h11,h18⟩ := setup_run p hv x u v w coins
  rw [run_coreA hv _ _ hb hc h11,h2]
  simp only [post,run_seq]
  rw [run_outG (a := 13) (by decide) _ _ (by simp [DHImpl.W])]
  rw [run_outG (a := 14) (by decide) _ _ (by simp [DHImpl.W])]
  have len : ∀ n : ℕ, ((toBits (DHImpl.W P) n).take P.width).length = P.width :=
    fun n => by simp [DHImpl.take_W]
  rw [run_outG (a := 18) (by decide) _ _ (by simp [h18,Prog.length_frame,len,cmtLen]; omega)]
  rw [run_outG (a := 10) (by decide) _ _ (by have := Sw_lt_W hv; simp; omega)]
  change _ = encodeTuple [encodeTuple [LinearSigma.groupWord P hv a, LinearSigma.groupWord P hv (u*a)],
    Schnorr.sc P a.val]
  have hlen (g k : ℕ) : (MultiTapeTM.frame (toBits P.width g) ++ MultiTapeTM.frame (toBits P.width k)).length =
      cmtLen P := by simp [Prog.length_frame,cmtLen]; omega
  simp only [Function.update_self, Function.update_of_ne (by decide : (18 : Fin 42) ≠ 14)]
  simp [h18,h1,DHImpl.take_W,take_Sw hv, group_eq, DHImpl.elt_eq, ZMod.val_mul, ZMod.val_natCast, a,
    sc_eq, Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  simp only [Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_nil] at h18 h1
  rw [h18,h1]
  simp only [List.nil_append]
  rw [List.take_of_length_le (le_of_eq (hlen _ _))]

/-- Raw machine law on the exact input passed by the primitive. -/
theorem run_commit (t : ℕ) (hv : P.Valid) (x : ZMod P.q) (y : ZMod P.q × ZMod P.q × ZMod P.q) :
    (machine P p t).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv) p,
      (model P hv).xword x,(model P hv).yword y]) =
    (LinearSigma.draw P.q t).map fun a => encodeTuple [(model P hv).vword ((model P hv).linear y a),
      (model P hv).xword a] := by
  obtain ⟨u,v,w⟩ := y
  let X := (model P hv).xword x
  let Y := (model P hv).yword (u,v,w)
  change (machB _ _ _ _ _).run (encodeTuple [pw P p,X,Y]) = _
  have hx : X.length = Sw P := length_sc _
  have hy : Y.length = stmtLen P := by
    change (encodeTuple [LinearSigma.groupWord P hv u, encodeTuple [LinearSigma.groupWord P hv v,
      LinearSigma.groupWord P hv w]]).length = _
    simp [group_eq, Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, ElGamalM.ElG.length_elt, stmtLen]
    omega
  have hi : (encodeTuple [pw P p,X,Y]).length ≤ nInC P p + 1 := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Prog.length_frame,nInC,skipLen,Fpw,hx,hy]
    omega
  rw [run_machB (shape P p t),List.take_of_length_le hi]
  let F (a : ZMod P.q) := encodeTuple [(model P hv).vword (a,u*a), (model P hv).xword a]
  calc _ = (BitString.uniformList t).map (fun c => F (val c)) := by
             congr 1
             funext c
             exact output p hv x u v w c
       _ = _ := by
         change (BitString.uniformList t).map ((fun n : ℕ => F n) ∘ val) = _
         rw [← PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp,LinearSigma.draw,PMF.map_comp]
         rfl

theorem cost_bound (t : ℕ) (hv : P.Valid) :
    (machine P p t).cost ≤ (8018 * 250^4 + 1038 * 3^42 * 75000^2) *
      (P.width + t + p.secBits + p.chalLen + 1)^4 := by
  let X := P.width + t + p.secBits + p.chalLen + 1
  have hS := Sw_le hv
  have hA : A P p t ≤ 130 * X := by
    simp only [A,setup,pcount,pcount_setupC,DHM.pcount_dropN,pcount_rd,List.length_nil,
      List.length_cons,skipLen, Fpw_eq,stmtLen,X]
    omega
  have hB : B P ≤ 25 * X := by
    simp only [B,post,pcount,pcount_outG,cmtLen,X]
    omega
  have hn : nInC P p ≤ 70 * X := by simp only [nInC,skipLen,Fpw_eq,stmtLen,X]; omega
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hm := mach_cost_le (shape P p t) size_coreA (nInC P p) (250*X) (75000*X) (by omega) (by omega)
  change _ ≤ _ * X^4
  have hh : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  calc _ ≤ _ := hm
       _ ≤ _ := by rw [mul_pow, mul_pow]; nlinarith only [hh]

end Foundations.ChaumPedersen.Commit
