import Definitions.Def_BPCopyTrace

open AdvancedEncryption.WE.BPCopyTrace

theorem solution (a : Fin 45) (c : Fin 15) :
    ¬ ∀ s : Fin 3, (scalarStep a.val s.val + c.val) % 15 = scalarStep 4 (scalarStep 4 s.val) := by
  have check : ∀ u : Fin 45, ∀ v : Fin 15, ¬ ∀ s : Fin 3,
      (scalarStep u.val s.val + v.val) % 15 = scalarStep 4 (scalarStep 4 s.val) := by decide
  exact check a c
