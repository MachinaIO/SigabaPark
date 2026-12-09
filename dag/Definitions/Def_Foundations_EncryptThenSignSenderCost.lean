import Definitions.Def_Foundations_SignatureReducerCost
import Definitions.Def_Foundations_EncryptThenSignSenderGame

/-! # Uniform cost of the adaptive cross-recipient strong-signature attacker
The resource bound includes all recipient selection, local encryption, host
forwarding and terminal forgery extraction. -/
namespace Foundations.EncryptThenSignSenderCost
open SigabaNeo MerkleBounds CSM SignatureReducerCost TDFExchange
open EncryptThenSignChannel SignatureExchangeDriver
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
def prepBound (B M : ℕ) :=
  250000000000*(routeK*(B+1)^4)*(routeK*(B+1)^4)*Carry.onFirstFactor (cap B)*M
theorem prepCost (g : Config) (B : ℕ) :
    (EncryptThenSignRecipients.prep g B).cost ≤prepBound B (RevocationTree.Call.singleCost (g.I.machine PKE.Alg.enc).cost) := by
  apply (Carry.cost_carry_le ..).trans
  have a:=cost_router (EncryptThenSignRecipients.layout B g).block (by exact of_decide_eq_true rfl)
  have b:=cost_router (EncryptThenSignRecipients.finish B).block (by exact of_decide_eq_true rfl)
  unfold Carry.carryFactor prepBound
  gcongr
  exact RevocationTree.Call.single_cost _
theorem adapterCost (g : Config) (A : Machine 1) (R : ℕ) :
    let B:=scale g A.time R
    (EncryptThenSignSenderGame.adapter g A R).cost≤budget A.time (4*B+2) R (4*B+2)
      (prepBound B (RevocationTree.Call.singleCost (g.I.machine PKE.Alg.enc).cost)) (routeK*(B+1)^4)*A.cost := by
  apply (SignatureExchangeDriver.cost ..).trans
  have h:=prepCost g (scale g A.time R)
  have p:=cost_router (MerkleLeafPorts.pack (scale g A.time R)).block (by change 28≤100;decide)
  dsimp only [EncryptThenSignSenderGame.ports,budget];gcongr

theorem uniform : ∃ C e : ℕ, ∀ (g : EncryptThenSignChannel.Config) (A : Machine 1) (R : ℕ),
    (EncryptThenSignSenderGame.reducer g A R).cost ≤ C*(protectedSize ⟨g,A,R⟩+1)^e := by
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
  have dr : P (fun a => (EncryptThenSignSenderGame.adapter a.g a.A a.R).cost) := by
    apply Poly.of_le _ (fun a : ProtectedInput => adapterCost a.g a.A a.R)
    dsimp only [SignatureExchangeDriver.budget,prepBound,Carry.carryFactor,Carry.onFirstFactor,TDFExchange.cap,RevocationTree.Call.singleCost]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have out : P (fun a => (EncryptThenSignProtected.output a.g a.A).cost) := by
    apply Poly.of_le _ (fun a : ProtectedInput => EncryptThenSignOutput.cost (a.A.time+a.g.rid.length) a.g.rid)
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  obtain ⟨C,e,ok⟩:=terminal _ _ _ _ dr out r
  exact ⟨C,e,fun g A R => ok ⟨g,A,R⟩⟩
end Foundations.EncryptThenSignSenderCost
