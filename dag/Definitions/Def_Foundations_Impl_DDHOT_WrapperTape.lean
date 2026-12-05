import Definitions.Def_Foundations_Impl_DDHOT_PowerTape

/-!
# Tape computation of the DDH receiver view

Registers 10–12 receive the three group elements. Register 15 contains the
selected ciphertext, 16 contains the third element times both message factors,
and 17 divides register 16 by register 15 using exponent q−1.
-/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DHM SchnorrM SchnorrM.SchnorrImpl ElGamalM ElGamalM.ElG
open NumberKit

def bitExp (P : DLog.ZpParams) (b : Bool) : ZMod P.q := if b then 1 else 0

def grab (P : DLog.ZpParams) (j : Fin 42) : Prog 42 :=
  GlueP.mvL j 0 P.width ⨾ .prim (.snoc j false)

theorem run_grab (P : DLog.ZpParams) (hv : P.Valid) (j : Fin 42) (hj : j ≠ 0)
    (s : Store 42) (a : ℕ) (tail : List Bool) (hx : s 0 = P.elt a ++ tail) (he : s j = []) :
    run (grab P j) s = Function.update (Function.update s 0 tail) j (wide P a) := by
  rw [grab, run_seq, GlueP.run_mvL hj, run_prim]
  simp [Prim.apply, hx, he, Function.update_of_ne hj, List.take_append_of_le_length,
    ← ElG.length_elt (P := P) a, Function.update_comm hj, padded P hv]

def wMap0 : Fin 28 → Fin 42 :=
  ![15, 11, 2, 5, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]

def wMap1 : Fin 28 → Fin 42 :=
  ![16, 12, 4, 5, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]

def wMap2 : Fin 28 → Fin 42 :=
  ![17, 15, 7, 5, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]

def wrapperCore : Prog 42 :=
  map wMap0 ModArith.powModP ⨾ map wMap1 ModArith.powModP ⨾ map wMap2 ModArith.powModP

def wrapperSetup (P : DLog.ZpParams) (σ i j : Bool) : Prog 42 :=
  setupC P ⨾ grab P 10 ⨾ grab P 11 ⨾ grab P 12 ⨾
    emitW 13 (wide P (bitExp P (if σ then j else i))) ⨾
    emitW 14 (wide P (bitExp P i + bitExp P j))

def wrapperPost (P : DLog.ZpParams) (t : ℕ) (σ : Bool) : Prog 42 :=
  outG 30 11 P.width ⨾ outG 30 (if σ then 17 else 15) P.width ⨾
    outG 30 (if σ then 15 else 17) P.width ⨾ emitW 1 (MultiTapeTM.frame [σ]) ⨾
    outG 1 2 t ⨾ outG 1 10 P.width ⨾ outG 1 30 (6*P.width+3)

theorem lf_grab (P : DLog.ZpParams) (j : Fin 42) : (grab P j).LoopFree :=
  ⟨GlueP.lf_mvL ..,trivial⟩

theorem cf_grab (P : DLog.ZpParams) (j : Fin 42) : (grab P j).CoinFree :=
  cf_seq (GlueP.cf_mvL ..) (by rfl)

theorem wrapperShape (P : DLog.ZpParams) (t : ℕ) (σ i j : Bool) :
    Shape t (wrapperSetup P σ i j) wrapperCore (wrapperPost P t σ)
      (3*t+1+pcount (wrapperSetup P σ i j)) (pcount (wrapperPost P t σ)) where
  lf_setup := ⟨lf_setupC _,lf_grab ..,lf_grab ..,lf_grab ..,lf_emitW' ..,lf_emitW' ..⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (cf_grab ..) (cf_seq (cf_grab ..)
    (cf_seq (cf_grab ..) (cf_seq (cf_emitW ..) (cf_emitW ..)))))
  wf_setup := wf_of_lf _ ⟨lf_setupC _,lf_grab ..,lf_grab ..,lf_grab ..,lf_emitW' ..,lf_emitW' ..⟩
  ng_core := rfl
  wf_core := ⟨WF.map (show Function.Injective wMap0 by decide) ModArith.wf_powModP,
    WF.map (show Function.Injective wMap1 by decide) ModArith.wf_powModP,
    WF.map (show Function.Injective wMap2 by decide) ModArith.wf_powModP⟩
  tbC_core := by simp only [wrapperCore,tbC,Prog.tbC_map,ModArith.tbC_powModP]; decide
  tbD_core := by simp only [wrapperCore,tbD,Prog.tbD_map,ModArith.tbD_powModP]; decide
  lf_post := ⟨lf_outG ..,lf_outG ..,lf_outG ..,lf_emitW' ..,lf_outG ..,lf_outG ..,lf_outG ..⟩
  cf_post := cf_seq (cf_outG ..) (cf_seq (cf_outG ..) (cf_seq (cf_outG ..)
    (cf_seq (cf_emitW ..) (cf_seq (cf_outG ..) (cf_seq (cf_outG ..) (cf_outG ..))))))
  wf_post := ⟨wf_outG ..,wf_outG ..,wf_outG ..,wf_emitW ..,wf_outG ..,wf_outG ..,wf_outG ..⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def wrapperPrep (P : DLog.ZpParams) (t : ℕ) (σ i j : Bool) : Machine :=
  machB t (wrapperSetup P σ i j) wrapperCore (wrapperPost P t σ) (3*P.width)

theorem cost_wrapperPrep (P : DLog.ZpParams) (t : ℕ) (σ i j : Bool) :
    (wrapperPrep P t σ i j).cost ≤ ElG.KM * (P.width+t+1)^4 := by
  apply machCost (wrapperShape P t σ i j)
  · simp only [wrapperCore, Prog.size, Prog.size_map, (ModArith.bounds_powModP 0).2.2]; decide
  · omega
  · simp only [wrapperSetup,pcount,pcount_setupC,pcount_emitW,grab,GlueP.pcount_mvL,
      wide,length_toBits,DHImpl.W]; omega
  · simp only [wrapperPost,pcount,pcount_outG,pcount_emitW,Prog.length_frame,List.length_singleton]; omega
  · omega

end Foundations.DDHOT.Tape
