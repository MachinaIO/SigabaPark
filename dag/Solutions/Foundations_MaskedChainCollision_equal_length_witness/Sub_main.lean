import Definitions.Def_Foundations_MaskedChainCollision

open Cslib Foundations Foundations.MaskedChainCollision 

theorem solution {D M : Type} [AddGroup D] (h : D × M → D) (k : ℕ → D) (i : ℕ) (x y : D) (ms ns : List M)
    (hlen : ms.length = ns.length) (hne : (x,ms) ≠ (y,ns))
    (he : digest h k i x ms = digest h k i y ns) :
    ∃ u ∈ inputs h k i x ms, ∃ v ∈ inputs h k i y ns, u ≠ v ∧ h u = h v := locate h k i x y ms ns hlen hne he
