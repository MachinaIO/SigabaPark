import Definitions.Def_Foundations_SaltCollisionCost
import Definitions.Def_Foundations_EnhancedSaltOutput
import Definitions.Def_Foundations_SigChallengeIDLaws

/-! # Instantiated costs of the two salted collision machines

A supported native key pair and slot suffice. The final polynomial charges
the public parameters, the two primitive descriptions, the signing-query
budget and the original forger. Its constants cover both terminal formats. -/
namespace Foundations.SaltedAttackCost
open SigabaNeo MerkleBounds SaltCollisionDriver SaltedTargetRelay
open SaltedNativeSecurity (bound hashM)
structure Input where
  p : TCRHash.Params
  h : Impl TCRHash.sig
  b : Signature.Params
  s : Impl Signature.sig
  A : Machine 1
  Q : ℕ
  k : W × W
  supported : k∈(Signature.keyGen b s).support
  j : Fin Q
  mode : Bool

noncomputable def size (i : Input) := bound i.p+(i.p.msgLens.toList.map (·+11)).sum+TCRHash.cost i.h+Signature.cost i.s+i.A.cost+
  (Signature.paramsWord i.b).length+i.Q
abbrev P := Poly size

noncomputable def setup (i : Input) :=
  setupOf ⟨i.p,i.b,i.s,i.mode,hashM i.p i.h,i.k.2,i.Q,i.A.time⟩
noncomputable def last (i : Input) := if i.mode then TDFExchange.router (SaltCollisionOutput.route i.A.time true).block
  else EnhancedSaltOutput.machine i.A.time
noncomputable def attack (i : Input) :=
  SaltCollisionCost.terminal (setup i) i.A i.j.val (SaltedKeyGame.publicWord i.b i.k.1) (last i)

theorem certificate : P (fun i => (attack i).cost) := by
  have n : P (fun i => bound i.p) := linear fun i => by unfold size;omega
  have t : P (fun i => i.A.time) := linear fun i => by unfold size Machine.cost;omega
  have a : P (fun i => i.A.cost) := linear fun i => by unfold size;omega
  have sc : P (fun i => Signature.cost i.s) := linear fun i => by unfold size;omega
  have hg : P (fun i => (i.h.machine TCRHash.Alg.hash).cost) := linear fun i => by unfold size TCRHash.cost Machine.cost;omega
  have hc : P (fun i => (hashM i.p i.h).cost) := by
    apply Poly.of_le _ (fun i : Input => NativeSaltedSignature.hashCost i.p i.h (bound i.p))
    unfold NativeSaltedSignature.hashBound RevocationTree.Call.singleCost
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have ht : P (fun i => (hashM i.p i.h).time) := hc.of_le (fun i => GGMRoutine.time_le_cost' (hashM i.p i.h))
  have keys (i : Input) := SigChallengeID.sig_sizes i.b i.s i.k i.supported
  have pk : P (fun i => i.k.1.length) := sc.of_le fun i => (keys i).1.trans (by unfold Signature.cost;omega)
  have sk : P (fun i => i.k.2.length) := sc.of_le fun i => (keys i).2.trans (by unfold Signature.cost;omega)
  have pw : P (fun i => (Signature.paramsWord i.b).length) := linear fun i => by unfold size;omega
  have q : P (fun i => i.Q) := linear fun i => by unfold size;omega
  have j : P (fun i => i.j.val) := q.of_le (fun i => i.j.isLt.le)
  have kl : P (fun i => i.p.keyLen) := n.of_le (fun i => by unfold bound;omega)
  have du : P (fun i => (SaltedCommitTape.dummy i.p).length) := (n.add (MerkleBounds.const 1)).of_le fun i => by simp [SaltedCommitTape.dummy,bound]
  have lens : P (fun i => (i.p.msgLens.toList.map (·+11)).sum) := linear fun i => by unfold size;omega
  have ss : P (fun i => (setup i).size) := by
    change P (fun i => 1+i.Q+i.A.time+i.p.keyLen+(SaltedCommitTape.dummy i.p).length+i.k.2.length+(Signature.paramsWord i.b).length+(hashM i.p i.h).time)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have x : P (fun i => (SaltedKeyGame.publicWord i.b i.k.1).length) := by
    simp only [SaltedKeyGame.publicWord,PRFMAC.length_two]; repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have ff : P (fun i => (last i).cost) := by
    have h (i : Input) : (last i).cost≤TDFExchange.routeK*(i.A.time+1)^4+EnhancedSaltOutput.budget i.A.time := by
      unfold last;split
      · exact (SaltCollisionOutput.cost _ _).trans (Nat.le_add_right ..)
      · exact (EnhancedSaltOutput.cost _).trans (Nat.le_add_left ..)
    apply Poly.of_le _ h
    unfold EnhancedSaltOutput.budget LinearSigma.Generic.charge Carry.onFirstFactor TDFExchange.cap
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  obtain ⟨c,e,h⟩ := SaltCollisionCost.uniform
  apply Poly.of_le _ (fun i : Input => h (setup i) i.A i.j.val (SaltedKeyGame.publicWord i.b i.k.1) (last i))
  change P (fun i => c*((setup i).size+(i.p.msgLens.toList.map (·+11)).sum+(hashM i.p i.h).cost+Signature.cost i.s+i.A.cost+i.j.val+(SaltedKeyGame.publicWord i.b i.k.1).length+(last i).cost+1)^e)
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem uniform : ∃ c e : ℕ, ∀ i : Input,(attack i).cost≤c*(size i+1)^e := by
  exact certificate
end Foundations.SaltedAttackCost
