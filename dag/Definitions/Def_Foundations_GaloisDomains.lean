import Definitions.Def_Foundations_GaloisCounter
import CslibFrontier.Probability.Uniform

namespace Foundations.GaloisDomains
open GaloisCounter Cslib.Probability.PMF
abbrev Slots {Q : ℕ} (b : Fin Q → ℕ) := Unit ⊕ (Σ i : Fin Q, Fin (b i+1))

def schedule {Q : ℕ} (N : Fin Q ↪ Nonce) (b : Fin Q → ℕ) (hb : ∀ i, b i ≤ 2^32-2) :
    Slots b → Addr
  | .inl _ => reserved
  | .inr ⟨i,j⟩ => (N i,⟨j.val+1,by have := j.isLt; have := hb i; omega⟩)

theorem mask_address {Q : ℕ} (N : Fin Q ↪ Nonce) (b : Fin Q → ℕ) (hb : ∀ i, b i ≤ 2^32-2)
    (i : Fin Q) : schedule N b hb (.inr ⟨i,0⟩) = mask (N i) := rfl

theorem data_address {Q : ℕ} (N : Fin Q ↪ Nonce) (b : Fin Q → ℕ) (hb : ∀ i, b i ≤ 2^32-2)
    (i : Fin Q) (j : Fin (b i)) : schedule N b hb (.inr ⟨i,j.succ⟩) = addr (N i) j := by
  have hj := j.isLt
  have hi := hb i
  simp [schedule,addr]; rw [Nat.mod_eq_of_lt (by omega)]

theorem injective {Q : ℕ} (N : Fin Q ↪ Nonce) (b : Fin Q → ℕ) (hb : ∀ i, b i ≤ 2^32-2) :
    Function.Injective (schedule N b hb) := by
  rintro (u|⟨i,j⟩) (v|⟨l,r⟩) h
  · cases u; cases v; rfl
  · have := congrArg (fun a : Addr => a.2.val) h; simp [schedule,reserved] at this
  · have := congrArg (fun a : Addr => a.2.val) h; simp [schedule,reserved] at this
  · have hl : i=l := N.injective (congrArg Prod.fst h)
    subst l
    have he := congrArg (fun a : Addr => a.2.val) h
    have hj : j=r := Fin.ext (Nat.add_right_cancel he)
    subst r; rfl

theorem uniform {F : Type} [Field F] [Fintype F] {Q : ℕ} (N : Fin Q ↪ Nonce)
    (b : Fin Q → ℕ) (hb : ∀ i, b i ≤ 2^32-2) :
    (uniformOfFintype (Addr → F)).map (fun f => f ∘ schedule N b hb) =
      uniformOfFintype (Slots b → F) := uniformOfFintype_map_comp (injective N b hb)

end Foundations.GaloisDomains
