import Definitions.Def_Foundations_SaltedNativeSecurity

/-! # Uniform native salted signature reducer cost

The actual TCR hash's tape description and the verifier scheme's signing
clock are included in the size measure. The constants are independent of
the chosen hash, signature algorithms, key length and adversary. -/
namespace Foundations.SaltedNativeCost
open SigabaNeo MerkleBounds SaltedNativeSecurity
structure Input where
  p : TCRHash.Params
  h : Impl TCRHash.sig
  s : Impl Signature.sig
  A : Machine 1

noncomputable def size (x : Input) := bound x.p+(x.p.msgLens.toList.map (·+11)).sum+
  TCRHash.cost x.h+Signature.cost x.s+x.A.cost
abbrev P := Poly size

theorem certificate : P (fun x => (reducer x.p x.h x.s x.A).cost) := by
  have n : P (fun x => bound x.p) := linear fun x => by unfold size;omega
  have k : P (fun x => x.p.keyLen) := n.of_le fun x => by unfold bound;omega
  have lens : P (fun x => (x.p.msgLens.toList.map (·+11)).sum) := linear fun x => by unfold size;omega
  have hash : P (fun x => (x.h.machine TCRHash.Alg.hash).cost) := linear fun x => by unfold size TCRHash.cost Machine.cost;omega
  have sc : P (fun x => (x.s.machine Signature.Alg.sign).time) := linear fun x => by unfold size Signature.cost;omega
  have a : P (fun x => x.A.cost) := linear fun x => by unfold size;omega
  have atime : P (fun x => x.A.time) := a.of_le fun x => by unfold Machine.cost;omega
  have hc : P (fun x => (hashM x.p x.h).cost) := by
    apply Poly.of_le _ (fun x : Input => NativeSaltedSignature.hashCost x.p x.h (bound x.p))
    unfold NativeSaltedSignature.hashBound RevocationTree.Call.singleCost
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have ht : P (fun x => (hashM x.p x.h).time) := hc.of_le fun x => GGMRoutine.time_le_cost' _
  have cap' := (n.add ht).add atime
  have capBound : P (fun x => cap x.p x.h x.A) := cap'
  obtain ⟨c,e,h⟩ := SaltedUniformCost.uniform
  apply Poly.of_le _ (fun x : Input => h true (cap x.p x.h x.A) x.p.keyLen (hashM x.p x.h) x.p.msgLens.toList x.A (x.s.machine Signature.Alg.sign).time)
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem uniform : ∃ c e : ℕ, ∀ (p : TCRHash.Params) (h : Impl TCRHash.sig) (s : Impl Signature.sig) (A : Machine 1),
    (reducer p h s A).cost ≤ c*(bound p+(p.msgLens.toList.map (·+11)).sum+
      TCRHash.cost h+Signature.cost s+A.cost+1)^e := by
  obtain ⟨c,e,ok⟩ := certificate
  exact ⟨c,e,fun p h s A => ok ⟨p,h,s,A⟩⟩
end Foundations.SaltedNativeCost
