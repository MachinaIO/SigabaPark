import Definitions.Def_Foundations_OkamotoCheckedSource

set_option maxHeartbeats 400000
namespace Foundations.OkamotoCheckedClock
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares IDHostCircuit
open OkamotoCheckedSource SigmaOrRawClockRules
open SigmaOrRawFields (domain)
structure Args where
  i : OkamotoClockedCost.Args
  p : SigmaProtocol.Params
def size (x : Args) := OkamotoClockedCost.size x.i+x.p.secBits+x.p.chalLen
noncomputable def inside (x : Args) := (source x.i.P x.p x.i.F).M
noncomputable def machine (x : Args) := OkamotoPublicSample.machine x.i.P x.i.t (inside x)
theorem capPrice : Poly size (fun x => (capture x.i.P x.i.F).bound) := by
  have w : Poly size (fun x => x.i.P.width) := linear (by intro x;unfold size OkamotoClockedCost.size;omega)
  have t : Poly size (fun x => x.i.t) := linear (by intro x;unfold size OkamotoClockedCost.size;omega)
  have m : Poly size (fun x => x.i.F.cost) := linear (by intro x;unfold size OkamotoClockedCost.size;omega)
  have s : Poly size (fun x => x.p.secBits) := linear (by intro x;unfold size;omega)
  have h : Poly size (fun x => x.p.chalLen) := linear (by intro x;unfold size;omega)
  have ns : Poly size (fun x => n x.i.P) := (((MerkleBounds.const 2).mul w).add ((MerkleBounds.const 2).mul w)).add (MerkleBounds.const 2)
  exact SigmaOrRawPairCost.pair (z:=size) (n:=fun x => n x.i.P)
    (f:=fun x => (root domain).gate (n x.i.P)) (g:=fun x => SigmaParallel.stage x.i.F) ns
    (SigmaOrRawWireClock.eval (z:=size) (root domain) (fun x => n x.i.P) ns) m
end Foundations.OkamotoCheckedClock
