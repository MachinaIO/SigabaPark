import Definitions.Def_Foundations_RSAFDHLiveRowCost

open Foundations RSAFDHLiveRowCost
open SigabaNeo Cslib MerkleBounds RSAHashStages RSAHashWires RSARevealInverterCost
open RSARevealLayoutCost RSAFDHLiveRow
open Foundations.RSAFDHLiveRowCost

/-- All runtime challenge row generators share a single description-inclusive polynomial in modulus and exponent widths and the bounded retry count. -/
theorem Foundations.RSAFDHLiveRowCost.freshRowCost : ∃ K d : ℕ,∀ x : Input,
    (RSAFDHLiveRow.machine (2*x.rp.primeBits) x.rp.e x.b x.T x.marked).cost≤K*(width x+1)^d := by sorry
