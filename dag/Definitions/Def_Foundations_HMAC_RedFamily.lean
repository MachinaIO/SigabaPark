import Definitions.Def_Foundations_HMAC_RedSimulation
import Definitions.Def_Foundations_HMAC_RedPrefixes

/-! Uniform polynomial bounds for the complete raw-key simulator. -/
set_option maxHeartbeats 4000000
namespace Foundations.HMAC.RedFamily
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.HashSignU Foundations.NMAC.Tape Foundations.Cascade.Tape Foundations.GlueP
open RedStep RedSimulation

theorem evaluator_cost : ∃ C e : ℕ, ∀ (s : Setting) b Z (hb : Impl PRF.sig),
    1 ≤ Z → (baseW b s.chainLen s.blockLen).length ≤ Z → s.fpad.length ≤ Z →
    s.chainLen ≤ Z → s.blockLen ≤ Z → s.maxBlocks ≤ Z → PRF.cost hb ≤ Z →
    (evaluator s b Z hb).cost ≤ C*Z^e := by
  obtain ⟨C,e,h⟩ := cost_both_uniform
  refine ⟨C+(GGMHM.KM+6*3^42*65*241)*16,e,?_⟩
  intro s b Z hb hz hw hp hc hn hm hi
  unfold evaluator
  split
  · apply (cost_wordMP _).trans
    change (GGMHM.KM+6*3^42*65*241)*16 ≤ _
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hz))
  · exact (h false _ [] _ _ _ _ _ _ _ hz hw (by simp) hp hc hn hm hc hi).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem family : ∃ C e : ℕ, ∀ (s : Setting) b Z (hb : Impl PRF.sig)
    (hf : List Bool → List Bool → List Bool) (pw : List Bool) (A : Machine 1),
    1 ≤ Z → (baseW b s.chainLen s.blockLen).length ≤ Z → s.chainLen+s.blockLen+s.maxBlocks ≤ Z →
    PRF.cost hb ≤ Z → pw.length ≤ Z → A.cost ≤ Z →
    s.chainLen+s.fpad.length=s.blockLen → IsBot s b hf hb → PRF.WellFormed (botParams s b) hb →
    ∃ S : Machine, (∀ k : List Bool, k.length=wordLen s → S.run k = keyGame s pw hf A k) ∧ S.cost ≤ C*Z^e := by
  obtain ⟨c,d,he⟩ := evaluator_cost
  apply Exists.intro; apply Exists.intro
  intro s b Z hb hf pw A hz hw hs hm hw' ha hp hB hF
  let M := evaluator s b Z hb
  let Q := handler s A.time M
  have hM := eval_run s b Z hf hb hp hB hF hs
  have hl := digest_length s hf hp (hlen_of_bot s b hf hb hB hF)
  obtain ⟨S,hS,hc⟩ := simulate s A pw hf Q (handler_run s A.time M (digest s hf) hM hl) (by
    intro q k hk
    unfold RedInput.answer
    split
    · simp
    · split
      · exact (hl k hk _ (by assumption)).le
      · simp)
  refine ⟨S,hS,hc.trans ?_⟩
  have heval : M.cost ≤ c*Z^d := he s b Z hb hz hw (by omega) (by omega) (by omega) (by omega) hm
  have hc' := (show s.chainLen ≤ Z by omega).trans (pv (Z := Z))
  have hb' := (show s.blockLen ≤ Z by omega).trans (pv (Z := Z))
  have hm' := (show s.maxBlocks ≤ Z by omega).trans (pv (Z := Z))
  have ha' := ha.trans (pv (Z := Z))
  have ht' := (show A.time ≤ A.cost from Nat.le_add_right ..).trans ha'
  have hpw := hw'.trans (pv (Z := Z))
  have hQ := Carry.cost_carry_le (RedHandler.prep (inParams s) (room s A.time)) M
    (RedHandler.finish (room s A.time)) (room s A.time)
  change Q.cost ≤ _ at hQ
  have hpr := RedHandler.prep_cost (inParams s) (room s A.time)
  have hfi := RedHandler.finish_cost (room s A.time)
  unfold Carry.carryFactor Carry.onFirstFactor at hQ
  unfold room at hpr hfi hQ
  have hx : (inParams s).maxBlocks ≤ 1*Z^1 := hm'
  have hy : (inParams s).blockLen ≤ 1*Z^1 := hb'
  unfold overhead H wordLen RedSimulation.lim
  repeat' first
    | with_reducible assumption
    | with_reducible apply hQ.trans
    | with_reducible apply hpr.trans
    | with_reducible apply hfi.trans
    | with_reducible apply (LamportPostU.unpack_cost _).trans
    | with_reducible apply (first_cost _).trans
    | unfold room
    | with_reducible apply pb_pow
    | with_reducible apply pb_mul
    | with_reducible apply pb_add hz
    | exact pc _

end Foundations.HMAC.RedFamily
