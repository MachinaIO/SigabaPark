import Definitions.Def_Foundations_OkamotoSessionOpen
import Definitions.Def_Foundations_OkamotoSessionRetire
import Definitions.Def_Foundations_SigmaOrRawAnswerCost
namespace Foundations.OkamotoSessionPrice
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaOrRawClockRules
structure Args where
  P : ZpParams
  valid : P.Valid
  p : SigmaProtocol.Params
  t : ℕ
  N : ℕ
  T : ℕ
  cap : ℕ
def size (i : Args) := i.P.width+i.p.secBits+i.p.chalLen+i.t+i.N+i.T+i.cap
theorem nonce : Poly size (fun i => (OkamotoSessionNonce.machine i.P i.t i.cap).M.cost) := by
  have w : Poly size (fun i => i.P.width) := linear (by intro i;unfold size;omega)
  have t : Poly size Args.t := linear (by intro i;unfold size;omega)
  have n : Poly size Args.cap := linear (by intro i;unfold size;omega)
  obtain ⟨K,e,h⟩ := OkamotoClosedKey.uniform
  have kg := ((MerkleBounds.const K).mul (((w.add t).add (MerkleBounds.const 1)).pow e)).of_le (fun i => h i.P i.t i.valid)
  let S := fun i : Args => OkamotoSessionNonce.prepare i.P i.t i.cap
  have prep : Poly size (fun i => (S i).bound) := (((MerkleBounds.const 4).mul n).add (MerkleBounds.const 15921400)).mul kg
  exact stageCost _ (GQCost.sqStage (a:=S) (b:=fun i => OkamotoSessionNonce.bundle.gate (S i).bound) prep
    (SigmaOrRawWireClock.eval _ _ prep))
theorem responder : Poly size (fun i => (OkamotoSessionReply.stage i.P i.p i.cap).M.cost) := by
  have w : Poly size (fun i => i.P.width+i.p.secBits+i.p.chalLen) := linear (by intro i;unfold size;omega)
  have c : Poly size (fun i => i.p.chalLen) := linear (by intro i;unfold size;omega)
  have n : Poly size Args.cap := linear (by intro i;unfold size;omega)
  have scalar : Poly size (fun i => (OkamotoSessionReply.arithmetic i.P i.p).cost) :=
    ((MerkleBounds.const _).mul ((w.add (MerkleBounds.const 1)).pow 4)).of_le (fun i =>
      Okamoto.Scalar.cost_Resp i.P i.p i.valid _ (by simp [OkamotoSessionReply.dummy]))
  let f := fun i : Args => OkamotoSessionReply.flatten.gate i.cap
  have ff := SigmaOrRawWireClock.eval (z:=size) OkamotoSessionReply.flatten Args.cap n
  exact stageCost _ (GQCost.sqStage (a:=f) (b:=fun i => SigmaOrRawGuard.stage (f i).bound i.p.chalLen (OkamotoSessionReply.arithmetic i.P i.p)) ff
    (SigmaOrRawGuard.price _ ff c scalar))
theorem retire : Poly size (fun i => (OkamotoSessionRetire.handler i.P i.p i.N i.T i.cap).M.cost) := by
  let cv := fun i : Args => (⟨OkamotoSessionRetire.args i.N i.T,(OkamotoSessionReply.stage i.P i.p i.cap).M⟩ : SigmaOrRawOpenCost.Args)
  have n : Poly size (fun i => i.N+i.T) := linear (by intro i;unfold size;omega)
  have cvp : Poly size (fun i => SigmaOrRawOpenCost.size (cv i)) := by
    simpa only [cv,SigmaOrRawOpenCost.size,OkamotoSessionRetire.args,SigmaOrRawIndex.size,List.length_nil,Nat.add_zero] using n.add responder
  exact substitute (z:=size) _ cv SigmaOrRawAnswerCost.uniform cvp
end Foundations.OkamotoSessionPrice
