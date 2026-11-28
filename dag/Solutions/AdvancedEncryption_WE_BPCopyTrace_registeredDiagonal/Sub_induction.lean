import Definitions.Def_BPCopyTrace

open AdvancedEncryption.WE AdvancedEncryption.WE.BPCopyTrace

theorem solution (C : CircuitSAT.Circuit CircuitSAT.inputs CircuitSAT.size)
    (x : Fin CircuitSAT.inputs → Bool) :
    CircuitSAT.Satisfies C x ↔ ∃ ys : List GateClaim,
      ys.map Prod.fst = C.gates ∧ accepts (address (List.ofFn x) ys).2 := by
  unfold CircuitSAT.Satisfies SigabaNeo.evalGates address
  dsimp only
  constructor
  · intro h
    exact ⟨honest C.gates (true :: List.ofFn x) true, honest_gates C.gates (true :: List.ofFn x) true,
      (honest_accepts C.gates (true :: List.ofFn x) true).mpr h⟩
  · rintro ⟨ys, hg, ha⟩
    have h := sound ys (true :: List.ofFn x) true ha
    rw [hg] at h
    exact h
