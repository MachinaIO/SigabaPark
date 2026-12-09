import Definitions.Def_Foundations_CipherLeak

open Foundations SigabaNeo SigabaNeo.Tape CipherLeak Cslib.Crypto.Protocols.PerfectSecrecy

theorem solution {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (L : ℕ) (hL : 2 ≤ L)
    (encode : α → List Bool) (hi : Function.Injective encode) (n : ℕ) :
    ¬ (substitutionCipher α L).PerfectlySecret ∧
    (repeatTest n).cost = repeatClock n +
      6 * (repeatP.size+4) * 3^5 * 3^0 * Machine.entryBits 5 (repeatP.size+4) 0 ∧
    ∀ (m c : Fin L → α), c ∈ ((substitutionCipher α L).ciphertextDist m).support →
      ∀ tail : List (List Bool),
        let i : Fin L := ⟨0,by omega⟩
        let j : Fin L := ⟨1,by omega⟩
        let input := encodeTuple (encode (c i) :: encode (c j) :: tail)
        input.length ≤ n → (repeatTest n).run input = PMF.pure [decide (m i = m j)] := by
  refine ⟨not_perfectlySecret_substitutionCipher hL, Kit.cost_machineC .., ?_⟩
  intro m c hc tail i j input hn
  rw [show input = _ from rfl,repeat_run _ _ _ _ hn]
  simp [hi.eq_iff,substitutionCipher_apply_eq_iff hc i j]
