import Definitions.Def_Foundations_Pairing_Group
import Definitions.Def_Foundations_DLog_Estimate

/-!
# Classical pairing assumption strength estimates

The cheapest applicable cost is measured in group operations or calibrated
NFS units. Source-group DLog recovers a challenge exponent. Nondegeneracy
also allows transfer to the target by pairing with a generator (MOV /
Frey–Rück). Target-field DLog attacks use the fixed-point L formula and
ten-bit record adjustment of DLog.Estimate. For degree twelve we include
Kim–Barbulescu exTNFS and special exTNFS, conservatively using the special-p
constant throughout the family. BN254 and BLS12-381 have small-seed
polynomial descriptions. As a calibration cross-check, the published rough
finite-field estimates in ePrint 2022/1145 are 103 and 123 bits respectively.
The complete-strength figures can be smaller because generic preprocessing
at fixed generators costs q^(1/3) online with q^(1/3) advice elements.
These are conjectural strength assignments. No attack machine is asserted.

For the auxiliary-input cases we count Cheon's q−1 and q+1 variants
(EUROCRYPT 2006, Journal of Cryptology 2010). The plus variant requires
powers through 2s. With powers through d and the other generator raised
to α, pairing also gives all target-group powers through d+1. In the book's
d-CDH challenge, pairing with the two supplied powers of h gives the
additional individual powers d+2 through 2d+2 relative to e(g₁,h).
The degree-two family receives zero by a conservative parameter policy.
-/

namespace Foundations.Pairing
namespace Estimate

open DLog.Estimate SigabaNeo.Lattices.Estimator

def fieldLog (P : Params) : Fx := (P.k : ℤ) * lg P.p

def attacks : List (AttackModel Params) :=
  [⟨"source Pollard rho",fun P => rho P.q⟩,
   ⟨"source BSGS",fun P => bsgs P.q⟩,
   ⟨"fixed-generator DLog with advice",fun P => preprocessing P.q⟩,
   ⟨"target NFS via pairing",fun P => nfs (fieldLog P)⟩,
   ⟨"target exTNFS",fun P => if P.sextic then tnfs (fieldLog P) else none⟩,
   ⟨"target special exTNFS",fun P => if P.sextic then snfs (fieldLog P) else none⟩]

def H (P : Params) : ℕ :=
  if P.k ≤ 2 then 0 else if P.check then toBits (minBits attacks P) else 0

structure PowerParams where
  grp : Params
  d : ℕ
  plusFactors : List ℕ

/-- Enumerate bounded divisors once each, even when a prime occurs
many times in the factorization. -/
def boundedDivisors (fs : List ℕ) (bound : ℕ) : List ℕ :=
  fs.eraseDups.foldl (fun ds f =>
    ((List.range (fs.count f+1)).map (fun i => f^i)).flatMap fun a =>
      (ds.filter (fun b => a*b ≤ bound)).map (a*·)) [1]

/-- The real-valued minus cost decreases up to √q, then increases.
The plus cost turns at the cube root of q/4. Evaluate the fixed-point
logarithms only on the nearest available divisor on each side. -/
def cheonCost (q bound : ℕ) (fs : List ℕ) (plus : Bool) : Option Fx :=
  if bound = 0 then none else
    let ds := boundedDivisors fs bound
    let (below,above) := ds.foldl (fun (t : ℕ × Option ℕ) s =>
      if (if plus then 4*s^3 else s^2) ≤ q then (max t.1 s,t.2)
      else (t.1,some (min s (t.2.getD s)))) (1,none)
    let bits := fun s => Fx.log2Add (Fx.idiv (lg q-lg s) 2)
      (if plus then lg s else Fx.idiv (lg s) 2)
    optMin (some (bits below)) (above.map bits)

/-- The d+1 contiguous powers in GT are available when α is given in
both sources and powers 1 through d are given in the first. -/
def powerH (X : PowerParams) (bookDCDH : Bool) : ℕ :=
  let P := X.grp
  if P.k ≤ 2 ∨ X.d = 0 ∨ P.q ≤ X.d + 2 then 0 else
  if P.check && qp1OK P.curve.cert P.q X.plusFactors then
    let minus := DLog.factorsPred P.curve.cert P.q
    let limit := if bookDCDH then 2*X.d+2 else X.d+1
    -- The two bases in the book game together cover all single powers to limit.
    let cheonM := cheonCost P.q limit minus false
    let cheonP := cheonCost P.q ((X.d+1)/2) X.plusFactors true
    toBits (optMin (minBits attacks P) (optMin cheonM cheonP))
  else 0

end Estimate
end Foundations.Pairing
