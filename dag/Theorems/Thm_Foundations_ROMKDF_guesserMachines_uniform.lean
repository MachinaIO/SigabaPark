import Definitions.Def_Foundations_ROMKDFSingle

open Foundations SigabaNeo ROMHashImpl ROMKDF

theorem Foundations.ROMKDF.guesserMachines_uniform  : ∃ C e : ℕ, ∀ (h : ROM.Params) (A : Machine 1),
    ∃ B : Machine, B.cost ≤ C*(1+h.maxInput+h.outLen+A.cost)^e ∧
      (∀ leak : ROM.Word, B.run (encodeTuple [paramsWord h,leak]) =
        (simulatedList h A leak).map encodeTuple) ∧
      ∀ j ≤ A.time, ∃ S : Machine, S.cost ≤ C*(1+h.maxInput+h.outLen+A.cost)^e ∧
        ∀ leak : ROM.Word, S.run (encodeTuple [paramsWord h,leak]) =
          (simulatedList h A leak).map (fun l => l.getD j []) := by sorry
