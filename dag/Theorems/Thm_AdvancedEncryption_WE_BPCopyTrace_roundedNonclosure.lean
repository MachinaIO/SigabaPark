import Definitions.Def_BPCopyTrace

open AdvancedEncryption.WE.BPCopyTrace

theorem AdvancedEncryption.WE.BPCopyTrace.roundedNonclosure (a : Fin 45) (c : Fin 15) :
    ¬ ∀ s : Fin 3, (scalarStep a.val s.val + c.val) % 15 = scalarStep 4 (scalarStep 4 s.val) := by sorry
