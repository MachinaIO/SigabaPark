import Definitions.Def_BPCopyTrace

open AdvancedEncryption.WE AdvancedEncryption.WE.BPCopyTrace

theorem AdvancedEncryption.WE.BPCopyTrace.registeredDiagonal (C : CircuitSAT.Circuit CircuitSAT.inputs CircuitSAT.size)
    (x : Fin CircuitSAT.inputs → Bool) :
    CircuitSAT.Satisfies C x ↔ ∃ ys : List GateClaim,
      ys.map Prod.fst = C.gates ∧ accepts (address (List.ofFn x) ys).2 := by sorry
