import Definitions.Def_Foundations_OkamotoSourcePrice

namespace Foundations.OkamotoCheckedClock
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares IDHostCircuit
open OkamotoCheckedSource SigmaOrRawClockRules
open SigmaOrRawFields (domain)
theorem uniform : ∃ K d : ℕ,∀ x : Args,(machine x).cost≤K*(size x+1)^d := by
  have w : Poly size (fun x => x.i.P.width) := linear (by intro x;unfold size OkamotoClockedCost.size;omega)
  have t : Poly size (fun x => x.i.t) := linear (by intro x;unfold size OkamotoClockedCost.size;omega)
  have whole := sourcePrice
  let scaled := fun x : Args => {x.i with F:=inside x}
  exact substitute (z:=size) (sz:=OkamotoClockedCost.size) (fun i => (OkamotoPublicSample.machine i.P i.t i.F).cost)
    scaled OkamotoPublicSample.uniform ((w.add t).add whole)
end Foundations.OkamotoCheckedClock
