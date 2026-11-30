import Definitions.Def_Foundations_IDTranscript
import Definitions.Def_Foundations_Impl_SchnorrID_Eav

/-! # Statistical transcript simulation for adaptive tape-machine eavesdroppers
Boneh–Shoup, Theorem 19.3. The simulator consumes the public verification
key. For a bounded adversary the additive error is at most the per-transcript
defect times its clock, even when it chooses requests from earlier replies.
-/
namespace Foundations.IDTranscriptError
open SigabaNeo Cslib IDTranscript NumberKit SchnorrID
open scoped ENNReal
def Close {α : Type} (μ ν : PMF α) (δ : ℝ≥0∞) :=
  ∀ f : α → ℝ≥0∞, (∀ a,f a≤1) → (∑' a, μ a*f a) ≤ (∑' a, ν a*f a)+δ

noncomputable def direct (p : ID.Params) (I : Impl ID.sig) (vk : W) (q : Fin 3 × W) :=
  ID.oracle p I ID.Attack.direct vk [] (ID.Attack.direct.channels.get q.1,q.2)

theorem relay_bound (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) (vk : W)
    (μ ν : PMF W) (δ : ℝ≥0∞) (h : Close μ ν δ) (event : Set (W × ID.GameState)) :
    let x := encodeTuple [ID.paramsWord p,vk]
    (A.runWith (relay (fun _ => μ) vk (direct p I vk)) x {}).toOuterMeasure event ≤
      (A.runWith (relay (fun _ => ν) vk (direct p I vk)) x {}).toOuterMeasure event + A.time*δ := by
  classical
  dsimp only
  rw [toOM_eq_tsum,toOM_eq_tsum]
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time
    (encodeTuple [ID.paramsWord p,vk])).1
  have hb' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) trCost) (progOf4 p A vk) A.time :=
    hb.of_le (fun q => by
      rcases q with m|q
      · simp
      · simp only [Sum.elim_inr,trCost];split_ifs <;> simp)
  apply Split.exp_le_hybrid _ _ trCost δ _ _ _ (fun a => by classical unfold Set.indicator;split_ifs <;> simp) hb'
  · intro q s hq
    have hn : q.1.val≠0 := by
      intro hz
      have he : q.1=0 := Fin.ext hz
      simp [trCost,he] at hq
    simp [relay,hn]
  · intro q s f hf
    by_cases hz : q.1.val=0
    · cases hs : s.impersonating <;> simp only [relay,hz,dif_pos,hs,Bool.false_eq_true,ite_false,ite_true]
      · rw [tsum_map_mul,tsum_map_mul]
        exact h _ (fun a => hf (a,s))
      · exact le_self_add
    · simp [relay,hz]

theorem experiment (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) (sim : W → PMF W)
    (δ : ℝ≥0∞) (h : ∀ k∈(ID.gen p I).support,Close (transcript p I k.1 k.2) (sim k.1) δ)
    (event : Set (W × ID.GameState)) :
    (ID.exp p I ID.Attack.eavesdropping A).toOuterMeasure event ≤
      (simulated p I sim A).toOuterMeasure event + A.time*δ := by
  classical
  unfold ID.exp simulated
  rw [PMF.bind_map,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply,←Split.tsum_mul_add_const]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk : k∈(ID.gen p I).support
  · apply mul_le_mul_of_nonneg_left _ zero_le
    refine le_trans (le_of_eq (congrArg (fun O : Fin 4 × W → StateT ID.GameState PMF W =>
      (A.runWith O (encodeTuple [ID.paramsWord p,k.1]) {}).toOuterMeasure event)
      (relay_eq p I (fun _ => transcript p I k.1 k.2) k.1 k.2 rfl))) ?_
    exact relay_bound p I A k.1 _ _ δ (h k hk) event
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hk];simp
end Foundations.IDTranscriptError
