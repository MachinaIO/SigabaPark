import Definitions.Def_Foundations_ThresholdDKGSealed

open Foundations
open Foundations.ThresholdDKGSealed
open Cslib Probability Cslib.Probability.PMF ThresholdDealerSharing
open scoped ENNReal
variable {q k N : ℕ} [Fact q.Prime] {G PK Coins Ct S : Type} [CommGroup G]
open Foundations.ThresholdDKGSealed

theorem solution (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (board : PMF S) (subtotal : S → Coeff q k)
    (coins : S → PMF (Fin N → Coins)) (b : ℕ) {Proof : Type}
    (prove : S → (Fin N → Coins) → Coeff q k → PMF Proof)
    (sim : S → Proposal N k G Ct → PMF Proof) (ε : ℝ≥0∞)
    (zk : ∀ s r c, CloseTo (prove s r c) (sim s (propose g pk x enc c r)) ε) :
    let V := view g pk x enc
    CloseTo (board.bind fun s => (coins s).bind fun r => (LinearSigma.draws q b k).bind fun c =>
      (prove s r c).map fun π => (V s r c (c+subtotal s),π))
      ((uniformOfFintype (Coeff q k)).bind fun total => board.bind fun s => (coins s).bind fun r =>
        let c := total-subtotal s
        (sim s (propose g pk x enc c r)).map fun π => (V s r c total,π))
      (((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) + ε) := by
  apply Foundations.ThresholdDKGSealed.transcript (g:=g) (pk:=pk) (x:=x) (enc:=enc) (board:=board) (subtotal:=subtotal) (coins:=coins) (b:=b) (prove:=prove) (sim:=sim) (ε:=ε) (zk:=zk) <;> assumption
