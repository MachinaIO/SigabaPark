import Definitions.Def_Foundations_OkamotoCheckedPrices

namespace Foundations.OkamotoCheckedClock
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares IDHostCircuit
open OkamotoCheckedSource SigmaOrRawClockRules
open SigmaOrRawFields (domain)
theorem sourcePrice : Poly size (fun x => (inside x).cost) := by
  have w : Poly size (fun x => x.i.P.width) := linear (by intro x;unfold size OkamotoClockedCost.size;omega)
  have t : Poly size (fun x => x.i.t) := linear (by intro x;unfold size OkamotoClockedCost.size;omega)
  have m : Poly size (fun x => x.i.F.cost) := linear (by intro x;unfold size OkamotoClockedCost.size;omega)
  have s : Poly size (fun x => x.p.secBits) := linear (by intro x;unfold size;omega)
  have h : Poly size (fun x => x.p.chalLen) := linear (by intro x;unfold size;omega)
  let f := fun x : Args => capture x.i.P x.i.F
  have capP := capPrice
  have joinP := SigmaOrRawWireClock.eval (z:=size) OkamotoCheckedSource.join (fun x => (f x).bound) capP
  have ck : Poly size (fun x => (Okamoto.PublicCheck.machineV x.i.P x.p).cost) :=
    ((MerkleBounds.const _).mul ((((w.add s).add h).add (MerkleBounds.const 1)).pow 4)).of_le
      (fun x => Okamoto.PublicCheck.cost_bound x.i.P x.p x.i.valid)
  exact chain (fun x => (f x).M) _
    (stageCost (z:=size) f capP) (chain (z:=size) (fun x => (OkamotoCheckedSource.join.gate (f x).bound).M) (fun x => Okamoto.PublicCheck.machineV x.i.P x.p) (stageCost (z:=size) (fun x => OkamotoCheckedSource.join.gate (f x).bound) joinP) ck)
end Foundations.OkamotoCheckedClock
