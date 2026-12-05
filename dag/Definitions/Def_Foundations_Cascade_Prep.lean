import Definitions.Def_Foundations_Cascade_Tape
import Definitions.Def_Foundations_GlueP

/-! # Loading a keyed cascade input

This program loads the initial key and the tuple of message blocks. It emits a
dummy call and an idle flag so the first round prepares the first actual call.
The only hard-coded word is a tuple containing the base PRF parameter word. -/

namespace Foundations.Cascade.Tape

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MerkleDamgard.MDL
open Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM

def loadP (pw : List Bool) (B : ℕ) : Prog 42 :=
  NumberKit.emitW 41 (encodeTuple [[],pw]) ⨾ frmN 41 3 B ⨾
  NumberKit.emitW 41 (encodeTuple [[false]]) ⨾ frmN 41 2 B

def loadRegs : List (Fin 42) := [1,2,3]

noncomputable def loadM (pw : List Bool) (B : ℕ) : Machine :=
  parseM loadRegs (loadP pw B) (B+1) B

theorem lf_loadP (pw : List Bool) (B : ℕ) : (loadP pw B).LoopFree :=
  ⟨DHM.lf_emitW .., lf_frmN .., DHM.lf_emitW .., lf_frmN ..⟩

theorem cf_loadP (pw : List Bool) (B : ℕ) : (loadP pw B).CoinFree :=
  EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (EtMR.cf_seq2 (cf_frmN ..)
    (EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (cf_frmN ..)))

theorem det_loadM (pw : List Bool) (B : ℕ) : (loadM pw B).Deterministic :=
  Kit.deterministic_machineC (.prog (parseP loadRegs (loadP pw B) (B+1))) (EtMR.cf_seq2 (cf_rdL 0 39 (B+1) loadRegs) (cf_loadP pw B)) _ _ _

theorem run_loadM (pw tag k msg : List Bool) (B : ℕ)
    (hn : (encodeTuple [tag,k,msg]).length ≤ B) :
    (loadM pw B).run (encodeTuple [tag,k,msg]) =
      PMF.pure (stW [] pw msg [false] k) := by
  have hl := hn
  rw [PRFMAC.length_three] at hl
  rw [loadM, run_parseM _ (by unfold Reserved loadRegs; decide) _ (lf_loadP ..) (cf_loadP ..) _ _ _ rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro w (rfl|rfl|rfl) <;> omega) hn]
  simp only [loadP, run_seq]
  rw [NumberKit.run_emitW 41 (encodeTuple [[],pw]), run_frmN (o := 41) (a := 3) (by decide) _ _ (by
      change msg.length ≤ B; omega), NumberKit.run_emitW,
    run_frmN (o := 41) (a := 2) (by decide) _ _ (by change k.length ≤ B; omega)]
  congr 1
  change (((([] ++ encodeTuple [[],pw]) ++ MultiTapeTM.frame msg) ++
    encodeTuple [[false]]) ++ MultiTapeTM.frame k) = _
  simp [stW, encodeTuple_cons, encodeTuple_nil, List.append_assoc]

theorem cost_loadM (pw : List Bool) (B : ℕ) : (loadM pw B).cost ≤
    KM * (B + 3*(8*(B+1)+2) + ((2*pw.length+2+1) + ((5*B+2) + (4+(5*B+2)))) + 2)^2 := by
  apply (cost_parseM_le loadRegs (lf_loadP pw B) (B+1) B).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [loadRegs, loadP, pcount, DHM.pcount_emitW, pcount_frmN,
    encodeTuple_cons, encodeTuple_nil, length_frame]

end Foundations.Cascade.Tape
