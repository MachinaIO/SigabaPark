import Definitions.Def_Foundations_FSSessionReplyTape

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution : ∃ K : ℕ, ∀ (n : ℕ) (q : FiatShamirROMSound.Port) (c : ROM.Word) (s s' : ROM.State) (out : FSHistorySound.Candidate),
    (∀ w ∈ FSSessionReplyTape.fields q.2 c out, w.length ≤ n) →
    (FSSessionReplyTape.machine n).cost ≤ K*(100*(FSSessionReplyTape.B n+1))^2 ∧
    (FSSessionReplyTape.machine n).run (encodeTuple (FSSessionReplyTape.fields q.2 c out)) =
      PMF.pure (FSSessionReplyTape.result (FSOneSession.response q s c (out,s'))) := by
  exact ⟨GGMHM.KM,fun n q c s s' out fit => ⟨FSSessionReplyTape.cost n,FSSessionReplyTape.law n q c s s' out fit⟩⟩
