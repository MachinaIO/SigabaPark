import Definitions.Def_Foundations_OkamotoHostStartPrice
import Definitions.Def_Foundations_OkamotoHostKeys
import Definitions.Def_Foundations_OkamotoHostPrice

namespace Foundations.OkamotoHostKeys
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares OkamotoClockedInverter OkamotoPublicRouting
open GQTape GQCost RSAHashStages RSAHashWires SchnorrM SchnorrM.SchnorrImpl SigmaOrRawClockRules
structure Args where
  P : ZpParams
  valid : P.Valid
  t : ℕ
  host : OkamotoPrivateHost.Config
def size (i : Args) := i.P.width+i.t+OkamotoPrivateHost.size i.host
theorem uniform : ∃ C d : ℕ,∀ i : Args,(machine i.P i.t i.host).cost≤C*(size i+1)^d := by
  let item := fun i : Args => OkamotoHostStartPrice.Args.mk i.P i.valid i.t
  have input : Poly size (fun i => OkamotoHostStartPrice.size (item i)) :=
    linear (fun i => by change i.P.width + i.t ≤ i.P.width + i.t + OkamotoPrivateHost.size i.host + 1;omega)
  have keyP := substitute (z:=size) (sz:=OkamotoHostStartPrice.size) (fun i => (setupKey i.P i.t).M.cost)
    item OkamotoHostStartPrice.uniform input
  have scaled : Poly size (fun i => OkamotoPrivateHost.size i.host) := linear (by intro i;unfold size;omega)
  have host := substitute (z:=size) (sz:=OkamotoPrivateHost.size) (fun i => (OkamotoPrivateHost.machine i).cost)
    Args.host OkamotoPrivateHost.uniform scaled
  exact chain (z:=size) (fun i => (setupKey i.P i.t).M) (fun i => OkamotoPrivateHost.machine i.host)
    keyP host
end Foundations.OkamotoHostKeys
