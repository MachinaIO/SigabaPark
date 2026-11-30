import Definitions.Def_Foundations_GaloisDomains

/-! Section 9.7. Split a single random-function table once, before any nonce or
message is chosen. Its full legal restriction is uniform even for adaptively
chosen encryptions, decryptions, and a final forgery at a previously used nonce. -/
namespace Foundations.GaloisAdaptiveDomains
open GaloisCounter GaloisLengths Cslib.Probability.PMF
abbrev Index := Fin (2^32-2)
abbrev Slot := Unit ⊕ (Nonce ⊕ (Nonce × Index))
def location : Slot → Addr
  | .inl _ => reserved
  | .inr (.inl n) => mask n
  | .inr (.inr (n,j)) => addr n j.val

def readSlot (a : Addr) : Option Slot :=
  if a = reserved then some (.inl ())
  else if a.2.val = 1 then some (.inr (.inl a.1))
  else if h : 2 ≤ a.2.val then some (.inr (.inr (a.1,⟨a.2.val-2,by have := a.2.isLt; omega⟩)))
  else none

theorem left (s : Slot) : readSlot (location s) = some s := by
  rcases s with u | (n | ⟨n,j⟩)
  · cases u; simp [location,readSlot]
  · have h : mask n ≠ reserved := fun e => (by decide : (1:Counter) ≠ 0) (congrArg Prod.snd e)
    change readSlot (mask n) = _
    unfold readSlot
    rw [if_neg h]
    rfl
  · have hj := j.isLt
    have hv : (addr n j.val).2.val = j.val+2 := Nat.mod_eq_of_lt (by omega)
    have h : addr n j.val ≠ reserved := by
      intro e
      have he := congrArg (fun a : Addr => a.2.val) e
      rw [hv] at he
      change j.val+2=0 at he
      omega
    simp only [location,readSlot,if_neg h,hv,if_neg (by omega : j.val+2 ≠ 1),dif_pos (by omega : 2 ≤ j.val+2)]
    congr 1

def restore {F : Type} [Zero F] (u : Slot → F) (a : Addr) : F :=
  ((readSlot a).map u).getD 0

theorem restore_at {F : Type} [Zero F] (f : Addr → F) (s : Slot) :
    restore (f ∘ location) (location s) = f (location s) := by simp [restore,left]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
theorem stream_eq (block : Block ≃ F) (f : Addr → F) (n : Nonce) (k : ℕ)
    (hk : (k+15)/16 ≤ 2^32-2) :
    stream block (restore (f ∘ location)) n k = stream block f n k := by
  have h : (payloadCalls n ((k+15)/16)).map (fun a => block.symm (restore (f ∘ location) a)) =
      (payloadCalls n ((k+15)/16)).map (fun a => block.symm (f a)) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact congrArg block.symm (restore_at f (.inr (.inr (n,⟨i.val,lt_of_lt_of_le i.isLt hk⟩))))
  simp only [stream,h]

abbrev Packet := {x : Input // (x.ct.length+15)/16 ≤ 2^32-2}
noncomputable def interfaces (block : Block ≃ F) (tag : (Length × Length) ↪ F) (f : Addr → F) :=
  (fun (n : Nonce) (x : Packet) => encrypt block tag f n x.val,
   fun (n : Nonce) (x : Packet) (t : F) => decrypt block tag f n (x.val,t))

theorem interface_eq (block : Block ≃ F) (tag : (Length × Length) ↪ F) (f : Addr → F) :
    interfaces block tag (restore (f ∘ location)) = interfaces block tag f := by
  have h₀ := restore_at f (.inl ())
  change restore (f ∘ location) reserved = f reserved at h₀
  have h₁ (n : Nonce) : restore (f ∘ location) (mask n) = f (mask n) := restore_at f (.inr (.inl n))
  have hc (n : Nonce) (x : Packet) : transform block (restore (f ∘ location)) n x.val =
      transform block f n x.val := by simp only [transform,stream_eq block f n _ x.property]
  apply Prod.ext
  · funext n x
    simp only [interfaces,encrypt,auth,hc,h₀,h₁]
  · funext n x t
    simp only [interfaces,decrypt,auth,hc,h₀,h₁]
    split <;> simp_all

theorem law (block : Block ≃ F) (tag : (Length × Length) ↪ F) :
    (uniformOfFintype (Addr → F)).map (interfaces block tag) =
      (uniformOfFintype (Slot → F)).map (fun u => interfaces block tag (restore u)) := by
  have hinj : Function.Injective location := fun a b h =>
    Option.some.inj ((left a).symm.trans ((congrArg readSlot h).trans (left b)))
  rw [← uniformOfFintype_map_comp (R := F) hinj,PMF.map_comp]
  exact congrArg (fun g => (uniformOfFintype (Addr → F)).map g)
    (funext fun f => (interface_eq block tag f).symm)

end Foundations.GaloisAdaptiveDomains
