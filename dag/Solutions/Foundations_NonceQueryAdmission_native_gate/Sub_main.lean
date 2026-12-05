import Definitions.Def_Foundations_NonceQueryAdmission

open Foundations SigabaNeo Cslib Foundations.NonceQueryAdmission Classical

theorem solution (p : NonceCipher.Params) (T B : ℕ) :
    (machine p T B).cost ≤ budget p T B ∧ ∀ (q : List Bool) (cs : List (List Bool)),
    cs.length≤T → (∀ c∈cs,c.length=p.nonceLen) → (encodeTuple [q,encodeTuple cs]).length ≤ B →
    (machine p T B).run (encodeTuple [q,encodeTuple cs]) =
      PMF.pure (if approved p q cs then [true] else []) := by
  exact ⟨cost ..,machine_law p T B⟩
