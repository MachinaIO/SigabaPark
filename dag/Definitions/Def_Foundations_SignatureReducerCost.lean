import Definitions.Def_Foundations_SaltedNativeCost
import Definitions.Def_Foundations_MerkleIndexedReduction
import Definitions.Def_Foundations_EncryptThenSignProtected

/-! # Uniform whole-machine bounds for protected signcryption and Merkle indexing
The bounds count the input adversary, fixed public words, encryption code,
leaf path width and capped signing responses. They include terminal extraction. -/
namespace Foundations.SignatureReducerCost
open SigabaNeo MerkleBounds CSM
set_option maxRecDepth 4096

theorem terminal {α : Type} (n : α → ℕ) (V : α → Machine 1) (F : α → Machine) (R : α → ℕ)
    (fixed : Poly n (fun a => (V a).cost)) (out : Poly n (fun a => (F a).cost)) (k : Poly n R) :
    Poly n (fun a => (NonceTerminalMachine.machine (V a) (NonceTerminalRoutines.core (V a) (F a)).time (R a) (F a)).cost) := by
  let P := Poly n
  have fixedT : P (fun a => (V a).time) := fixed.of_le fun _ => Nat.le_add_right _ _
  have outT : P (fun a => (F a).time) := out.of_le fun _ => Nat.le_add_right _ _
  let clock := fun a : α => (NonceTerminalRoutines.core (V a) (F a)).time
  have ck : P clock := by
    apply Poly.of_le _ (fun a : α => (Nat.le_add_right _ _).trans ((OutQ.cost_outQuery_le ..).trans
      (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost (V a)))))
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have w : P (fun a => NonceTerminalRoutines.span (clock a) (R a) (F a)) := by
    unfold NonceTerminalRoutines.span;repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have mx : P (fun a => max (R a) (F a).time) := (k.add outT).of_le
    fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  have budget : P (fun a => NonceTerminalCost.budget (clock a) (R a) (F a)) := by
    simp only [NonceTerminalCost.budget,NonceSealTape.glueBudget,NonceTerminalLocal.localBudget,
      NonceTerminalLocal.rawCost,NonceSealTape.width]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  apply Poly.of_le _ (fun a : α => NonceTerminalCost.cost (V a) (clock a) (R a) (F a))
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

structure MerkleInput where
  A : Machine 1
  w : ℕ
  d : ℕ
  R : ℕ
noncomputable def merkleSize (a : MerkleInput) := a.A.cost+a.w+a.d+a.R
theorem merkle : ∃ C e : ℕ, ∀ (A : Machine 1) (w d R : ℕ),
    (MerkleIndexedReduction.reducer A w d R).cost ≤ C*(A.cost+w+d+R+1)^e := by
  let P := Poly merkleSize
  have aa : P (fun a => a.A.cost) := linear fun a => by unfold merkleSize;omega
  have t : P (fun a => a.A.time) := aa.of_le fun _ => Nat.le_add_right _ _
  have w : P (fun a => a.w) := linear fun a => by unfold merkleSize;omega
  have d : P (fun a => a.d) := linear fun a => by unfold merkleSize;omega
  have r : P (fun a => a.R) := linear fun a => by unfold merkleSize;omega
  have dr : P (fun a => (MerkleLeafDriver.adapter a.A a.w a.d a.R).cost) := by
    apply Poly.of_le _ (fun a : MerkleInput => MerkleLeafDriver.cost a.A a.w a.d a.R)
    dsimp only [MerkleLeafPorts.budget,SignatureExchangeDriver.budget,MerkleLeafPorts.firstCost,
      LinearSigma.Generic.charge,NonceSealTape.glueBudget,NonceSealTape.width,MerkleLeafPorts.scale,
      Carry.onFirstFactor,TDFExchange.cap]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have out : P (fun a => (MerkleIndexedReduction.output a.A).cost) :=
    ((MerkleBounds.const _).mul ((t.add (MerkleBounds.const 1)).pow 4)).of_le fun a => MerkleForgeryWire.cost a.A.time
  obtain ⟨C,e,ok⟩:=terminal _ _ _ _ dr out r
  exact ⟨C,e,fun A w d R => ok ⟨A,w,d,R⟩⟩

structure ProtectedInput where
  g : EncryptThenSignChannel.Config
  A : Machine 1
  R : ℕ
noncomputable def protectedSize (a : ProtectedInput) := a.A.cost+a.R+(PKE.paramsWord a.g.p).length+
  a.g.pk.length+a.g.sid.length+a.g.rid.length+(a.g.I.machine PKE.Alg.enc).cost
theorem protectedCost : ∃ C e : ℕ, ∀ (g : EncryptThenSignChannel.Config) (A : Machine 1) (R : ℕ),
    (EncryptThenSignProtected.reducer g A R).cost ≤ C*(protectedSize ⟨g,A,R⟩+1)^e := by
  let P := Poly protectedSize
  have aa : P (fun a => a.A.cost) := linear fun a => by unfold protectedSize;omega
  have t : P (fun a => a.A.time) := aa.of_le fun _ => Nat.le_add_right _ _
  have r : P (fun a => a.R) := linear fun a => by unfold protectedSize;omega
  have rid : P (fun a => a.g.rid.length) := linear fun a => by unfold protectedSize;omega
  have e : P (fun a => (a.g.I.machine PKE.Alg.enc).cost) := linear fun a => by unfold protectedSize;omega
  have ec : P (fun a => (EncryptThenSignChannel.cipher a.g).cost) := by
    apply Poly.of_le _ (fun a : ProtectedInput => RevocationTree.Call.single_cost (a.g.I.machine PKE.Alg.enc))
    unfold RevocationTree.Call.singleCost;repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have et : P (fun a => (EncryptThenSignChannel.cipher a.g).time) := ec.of_le fun _ => Nat.le_add_right _ _
  have B : P (fun a => EncryptThenSignChannel.scale a.g a.A.time a.R) := by
    apply ((MerkleBounds.linear (fun _ => le_rfl)).add (et.add (MerkleBounds.const 1))).of_le
    intro a;unfold protectedSize EncryptThenSignChannel.scale;have : a.A.time≤a.A.cost := Nat.le_add_right _ _;omega
  have dr : P (fun a => (EncryptThenSignChannel.adapter a.g a.A a.R).cost) := by
    apply Poly.of_le _ (fun a : ProtectedInput => EncryptThenSignChannel.cost a.g a.A a.R)
    dsimp only [SignatureExchangeDriver.budget,EncryptThenSignChannel.prepCost,RevocationTree.Call.singleCost]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have out : P (fun a => (EncryptThenSignProtected.output a.g a.A).cost) := by
    apply Poly.of_le _ (fun a : ProtectedInput => EncryptThenSignOutput.cost (a.A.time+a.g.rid.length) a.g.rid)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  obtain ⟨C,e,ok⟩:=terminal _ _ _ _ dr out r
  exact ⟨C,e,fun g A R => ok ⟨g,A,R⟩⟩
end Foundations.SignatureReducerCost
