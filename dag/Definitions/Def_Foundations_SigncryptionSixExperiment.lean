import Definitions.Def_Foundations_SigncryptionSixAdmission
/-! # The signed six-port adversary in the ordinary key-sampled PKE CCA game
The native confidentiality adversary receives the real public-key view. All
protected calls share the same challenge ciphertext history. The test bit is
retained through the actual secret-key decryption oracle. -/
namespace Foundations.SigncryptionSixExperiment
open SigabaNeo Cslib SigncryptionSixChannels
abbrev W := List Bool
noncomputable def experiment (k : Keys) (L : ℕ) (bit : Bool) (A : Machine 6) :=
  let p:=k.sender.p
  let I:=k.sender.I
  let E:=PKE.cost I+1
  let c:=config k A.time L
  let T:=(SigncryptionSixRelay.machine c A).time
  (PKE.keyGen p I).bind fun keys =>
    (A.runWith (SigncryptionSixRelay.joint c (SigncryptionCCATransport.oracle
      (SigncryptionSignedTransport.law k.sp k.sender.sid k.senderSK k.sender.rid k.sig T E)
      (PKE.ccaOracle p I false bit keys.1 keys.2))) (PKE.view p keys.1) ([],[])).map fun z=>(z.1,z.2.2)
theorem game (k : Keys) (L : ℕ) (bit : Bool) (A : Machine 6) :
    PKE.ccaExp k.sender.p k.sender.I false bit (machine k L (PKE.cost k.sender.I+1) A)=experiment k L bit A := by
  unfold PKE.ccaExp experiment
  apply congrArg (PMF.bind _);funext keys
  exact adaptive k L _ A _ _ _
theorem security (k : Keys) (L : ℕ) (A : Machine 6) (secure : PKE.CCASecure k.sender.p k.sender.I) :
    IndistBits k.sender.p.secBits (machine k L (PKE.cost k.sender.I+1) A).cost
      (outputsOne (experiment k L false A)) (outputsOne (experiment k L true A)) := by
  rw [←game,←game]
  exact secure _
end Foundations.SigncryptionSixExperiment
