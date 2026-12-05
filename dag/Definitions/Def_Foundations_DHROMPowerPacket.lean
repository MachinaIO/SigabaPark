import Definitions.Def_Foundations_DHSigncryptionDerive
import Definitions.Def_Foundations_FDHImageProcessor
import Definitions.Def_Foundations_ThresholdSplice
import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_RevocationTreeCipherCall

/-! # Compiled DH power and insertion into a ROM query
The packet contains the private exponent, the peer's submitted word and a
framed public context. The tape runs the concrete prime-field DH machine
even on adversarial peer words and inserts its actual answer at the chosen
slot. -/
namespace Foundations.DHROMPowerPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM DLog
open GGMHM GlueP ElGamalM DHM.DHImpl
def prep (pw : Word) (B : ℕ) : Prog 42 := putW 4 pw ⨾ frmL 5 B [4,1,2] ⨾ frmL 41 (6*B+3) [5,3]
theorem flags (pw : Word) (B : ℕ) : (prep pw B).LoopFree ∧ (prep pw B).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,
    Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩
noncomputable def front (pw : Word) (B : ℕ) := parseM [1,2,3] (prep pw B) (B+1) (6*B+3)
theorem ready (pw sk pk ctx : Word) (B : ℕ) (h0 : pw.length≤B) (h1 : sk.length≤B)
    (h2 : pk.length≤B) (h3 : ctx.length≤B) :
    (front pw B).run (encodeTuple [sk,pk,ctx]) = PMF.pure (encodeTuple [encodeTuple [pw,sk,pk],ctx]) := by
  rw [front,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;>omega) (by simp [GGM.length_encodeTuple'];omega)]
  simp only [prep,run_seq,run_putW]
  rw [run_frmL_full 5 B [4,1,2] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL 41 _ [5,3] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl <;>simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]
noncomputable def evaluator (P : ZpParams) (p : KeyExchange.Params) (t : ℕ) :=
  RevocationTree.Call.single ((impl P p t).machine KeyExchange.Alg.alice2)
theorem evaluated (P : ZpParams) (p : KeyExchange.Params) (t : ℕ) (sk pk : Word) :
    (evaluator P p t).run (encodeTuple [KeyExchange.paramsWord p,sk,pk]) = DHSigncryptionDerive.power P p t sk pk := by
  rw [evaluator,RevocationTree.Call.single_run,DHSigncryptionDerive.power,Glue.out1_eq_map _ _ (by decide)]
noncomputable def bound (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ) := B+(evaluator P p t).time
noncomputable def machine (P : ZpParams) (p : KeyExchange.Params) (t B j : ℕ) :=
  let D := bound P p t B
  Carry.carry (front (KeyExchange.paramsWord p) B) (evaluator P p t)
    (ThresholdSplice.insertM (4*D+2) D j) (24*B+12)

theorem run (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ) (sk pk : Word) (l r : List Word)
    (hp : (KeyExchange.paramsWord p).length≤B) (hsk : sk.length≤B) (hpk : pk.length≤B)
    (ctx : (encodeTuple (l++r)).length≤B) :
    (machine P p t B l.length).run (encodeTuple [sk,pk,encodeTuple (l++r)]) =
      (DHSigncryptionDerive.power P p t sk pk).map (fun w => encodeTuple (l++w::r)) := by
  let M := evaluator P p t
  let D := bound P p t B
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ [encodeTuple (l++r)] (ready _ _ _ _ B hp hsk hpk ctx) (by
    rw [PRFMAC.length_two]
    have e : (encodeTuple [KeyExchange.paramsWord p,sk,pk]).length≤6*B+3 := by simp [GGM.length_encodeTuple'];omega
    omega),
    ←evaluated,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have h := MLoop.length_le_time_of_mem_run _ _ _ hw
  have hW : w.length≤D := by dsimp [D,bound];omega
  have hD : B≤D := by dsimp [D,bound];omega
  apply ThresholdSplice.insert_run _ _ _ _ _ hW
  · intro z hz
    exact (SchnorrID.length_le_encodeTuple_of_mem (List.mem_append_left r hz)).trans (ctx.trans hD)
  · rw [PRFMAC.length_two];omega
end Foundations.DHROMPowerPacket
