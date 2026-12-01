import Definitions.Def_Foundations_SigmaAdaptiveSchedule

namespace Foundations.SigmaAdaptiveScheduleCost
open SigabaNeo Cslib ShamirRoot Yao.PrepWriter Cascade.PacketRoute SigmaAdaptiveSchedule
theorem tupleB (xs : List Writer) (Z : ℕ) (small : ∀ w∈xs,w.bound≤Z) :
    (tuple xs).bound≤xs.length*(2*Z+1)+1 := by
  induction xs with
  | nil => simp [tuple,lit]
  | cons w ws ih =>
    have a := small w (by simp)
    have t := ih (fun x hx => small x (by simp [hx]))
    simp only [tuple,cat,framed,List.length_cons,Nat.succ_mul ws.length]
    omega
def blockBound (c : Config) := c.i.B*c.h+6*c.h+5
def bankBound (c : Config) := c.i.B*(2*blockBound c+1)+1
def argBound (c : Config) := 128*(c.i.g+c.x.length+bankBound c+1)
theorem arg (c : Config) (k : ℕ) (hk : k ≤ c.i.g) : (col c k).bound≤argBound c := by
  have b := tupleB (List.ofFn fun j : Fin c.i.B => slice 2 (j.val*c.h) c.h) (blockBound c) (by
    intro w hw;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    have le := Nat.mul_le_mul_right c.h j.isLt.le
    simp only [slice,blockBound];omega)
  simp only [List.length_ofFn] at b
  change _≤bankBound c at b
  change 2*(tuple [slice 1 0 k,lit c.x]).bound+1+
    (2*(tuple (List.ofFn fun j : Fin c.i.B => slice 2 (j.val*c.h) c.h)).bound+1+(2*(lit []).bound+1+(lit []).bound))≤_
  simp only [argBound,tuple,cat,framed,lit,slice,List.length_nil] at b ⊢
  omega
def longest (c : Config) := argBound c+6*cap c+5
theorem writer (c : Config) : (wire c (cap c)).bound≤(c.i.g+1+4)*(2*longest c+1)+1 := by
  unfold wire
  apply (tupleB _ (longest c) ?_).trans
  · simp
  · intro w hw;rw [List.mem_append] at hw
    rcases hw with h|h
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      have b := arg c k (by simpa using hk)
      unfold longest;omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp [longest,field,slice]
end Foundations.SigmaAdaptiveScheduleCost
