import Definitions.Def_Foundations_Winternitz_Chain

/-!
# A costed input machine for the Winternitz message encoding

The machine takes the raw message and outputs a tuple of unary chain indices,
the format consumed by the chain evaluator. The law is required on messages
of the configured length. A caller can carry the rest of its state through the
call. Both the cost of that call and the size of the result are bounded.
-/

namespace Foundations.Winternitz

open SigabaNeo Cslib Turing

def countsWord (cs : List ℕ) : List Bool := encodeTuple (cs.map unary)

structure EncoderLaw (p : Params) (P : List Bool → List ℕ) (E : Machine) : Prop where
  deterministic : E.Deterministic
  run : ∀ m : List Bool, m.length = p.msgLen → E.run m = PMF.pure (countsWord (P m))

theorem decode_countsWord (cs : List ℕ) : (Glue.decL (countsWord cs)).map List.length = cs := by
  rw [countsWord, Glue.decL_encodeTuple, map_length_unary]

theorem countsWord_le_cost {p : Params} {P : List Bool → List ℕ} {E : Machine}
    (h : EncoderLaw p P E) (m : List Bool) (hm : m.length = p.msgLen) :
    (countsWord (P m)).length ≤ E.cost :=
  (MLoop.length_le_time_of_mem_run E m _ (by rw [h.run m hm]; simp)).trans E.time_le_cost

theorem countsWord_le_range {p : Params} {P : List Bool → List ℕ}
    (h : IntoRange p.msgLen p.iters p.chains P) (m : List Bool) (hm : m.length = p.msgLen) :
    (countsWord (P m)).length ≤ p.chains * (2*p.iters+1) := by
  obtain ⟨hl,hd⟩ := h m hm
  unfold countsWord
  have hc := Glue.length_encodeTuple_le ((P m).map unary) p.iters (by
    intro u hu
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
    have hi' := hd i (hl ▸ hi)
    rw [List.getD_eq_getElem _ _ hi] at hi'
    simpa [unary] using hi')
  simpa [hl] using hc

/-- The encoded chain counts replace the message while the suffix is carried unchanged. -/
theorem run_encoder_with_state {p : Params} {P : List Bool → List ℕ} {E : Machine}
    (h : EncoderLaw p P E) (m rest : List Bool) (hm : m.length = p.msgLen)
    (L : ℕ) (hL : (MultiTapeTM.frame m ++ rest).length ≤ L) :
    (Carry.onFirst E L).run (MultiTapeTM.frame m ++ rest) =
      PMF.pure (MultiTapeTM.frame (countsWord (P m)) ++ rest) := by
  rw [Carry.run_onFirst _ _ _ _ hL,h.run m hm,PMF.pure_map]

theorem cost_encoder_with_state (E : Machine) (L : ℕ) :
    (Carry.onFirst E L).cost ≤ (4*L+15921400)*E.cost := Carry.cost_onFirst_le E L

/-- All numerical inputs to the uniform cost bound, including both supplied machines. -/
def uniformSize (p : Params) (k t : ℕ) (E : Machine) (g : Impl IterOneWay.sig) : ℕ :=
  p.secBits + p.len + p.iters + p.msgLen + p.chains + k + t + E.cost + IterOneWay.cost g + 1

end Foundations.Winternitz
