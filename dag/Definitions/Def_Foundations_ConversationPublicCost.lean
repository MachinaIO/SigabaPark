import Definitions.Def_Foundations_ConversationPublicStart

/-! # Joint uniform price of generating the views and rewinding the adversary -/
namespace Foundations.ConversationPublicStart
open SigabaNeo
theorem uniform : ∃ K d : ℕ, ∀ {K₀ V S C B Y : Type} {q r t Q : ℕ} [NeZero q]
    [Fintype C] [Nonempty C] [DecidableEq C] {e : ZMod q ≃ C}
    {A : S → ConversationForkTape.Vec r C → ConversationForkTape.Result r B}
    {out : Option (Fin r × B × B) → Y} (P : ConversationForkTape.Ports r t e A out)
    {key : K₀ → List Bool} {view : V → List Bool} {sim : K₀ → PMF V}
    {start : K₀ → (Fin Q → V) → PMF S} (N : Samplers P Q key view sim start),
    (machine P N).cost ≤ K*(N.width+Q+2*N.sampler.cost+N.initializer.cost+
      (r+t+P.cap+P.prepare.cost+P.adv.cost+P.splice.cost+P.finish.cost)+1)^d := by
  obtain ⟨K,d,h⟩ := ConversationQueue.uniform
  obtain ⟨L,f,j⟩ := ConversationForkTape.uniform
  refine ⟨500000*K*L,d+f,?_⟩
  intro K₀ V S C B Y q r t Q _ _ _ _ e A out P key view sim start N
  let X := N.width+Q+2*N.sampler.cost+N.initializer.cost+
    (r+t+P.cap+P.prepare.cost+P.adv.cost+P.splice.cost+P.finish.cost)+1
  have a : (boot P N).cost ≤ K*X^d := (h N.sampler N.sampler N.initializer N.width 0 Q).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold X;omega) _))
  have b : (ConversationForkTape.machine P).cost ≤ L*X^f := (j P).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold X;omega) _))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*(K*X^d)*(L*X^f) := Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b
       _ = 500000*K*L*X^(d+f) := by rw [pow_add];ring

end Foundations.ConversationPublicStart
