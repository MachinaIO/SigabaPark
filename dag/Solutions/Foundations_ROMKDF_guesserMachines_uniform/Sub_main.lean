import Definitions.Def_Foundations_ROMKDFRecorderCost

open Foundations SigabaNeo ROMHashImpl ROMKDF

theorem solution  : ∃ C e : ℕ, ∀ (h : ROM.Params) (A : Machine 1),
    ∃ B : Machine, B.cost ≤ C*(1+h.maxInput+h.outLen+A.cost)^e ∧
      (∀ leak : ROM.Word, B.run (encodeTuple [paramsWord h,leak]) =
        (simulatedList h A leak).map encodeTuple) ∧
      ∀ j ≤ A.time, ∃ S : Machine, S.cost ≤ C*(1+h.maxInput+h.outLen+A.cost)^e ∧
        ∀ leak : ROM.Word, S.run (encodeTuple [paramsWord h,leak]) =
          (simulatedList h A leak).map (fun l => l.getD j []) := by
  obtain ⟨K,e,bound⟩ := RecorderCost.both
  refine ⟨K,e,fun h A => ?_⟩
  let B := Recorder.machine h A
  have hrec : Records h A B := Recorder.records h A
  have hb := bound h A
  refine ⟨B,(Nat.le_add_right _ _).trans hb,hrec,?_⟩
  intro j hj
  refine ⟨SlotTape.single B j,?_,SlotTape.selects h A B hrec j⟩
  apply (SlotTape.single_cost B j).trans
  apply le_trans _ ((Nat.le_add_left _ _).trans hb)
  dsimp [B]
  gcongr
