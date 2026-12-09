import Definitions.Def_Foundations_SpongeTrace

open Cslib Foundations Foundations.SpongeTrace Cslib.Crypto Cslib.Crypto.Sponge

theorem Foundations.SpongeTrace.bidirectional_collision_witness  {r c : ℕ} {O : Type} (hr : 0 < r)
    (π : Equiv.Perm (BitString r × BitString c)) (proj : BitString r × BitString c → O)
    (F I : BitString r × BitString c → Prop) (k : ℕ) {s t : List Bool} (hne : s ≠ t)
    (hit : hash π proj (k+1) s = hash π proj (k+1) t)
    (cover : ∀ x, (IsInput π (toBlocks r (pad r s)) x ∨ IsInput π (toBlocks r (pad r t)) x) → F x ∨ I x) :
    ImageCollision π proj F ∨ ZeroCapacity π F ∨ ImageCollision π Prod.snd F ∨
      invZero I ∨ cross π F I := by sorry
