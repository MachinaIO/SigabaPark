import Definitions.Def_Foundations_SigmaOrRawClockRules

namespace Foundations.SigmaOrRawWireClock
open SigabaNeo ShamirRoot MerkleBounds IDHostCircuit
theorem eval {I : Type} {z : I → ℕ} {a : Input ℕ id} (w : Wire a) (n : I → ℕ)
    (h : Poly z n) : Poly z (fun i => (w.gate (n i)).bound) :=
  SigmaOrRawClockRules.substitute (z:=z) (sz:=id) (fun j => (w.gate j).bound) n w.cost h
end Foundations.SigmaOrRawWireClock
