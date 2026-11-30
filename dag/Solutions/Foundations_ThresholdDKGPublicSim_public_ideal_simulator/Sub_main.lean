import Definitions.Def_Foundations_ThresholdDKGPublicSim

open Foundations
open Foundations.ThresholdDKGPublicSim
open Cslib.Probability.PMF ThresholdDealerSharing ThresholdFeldmanSharing ThresholdElGamalFull
variable {q k N : ℕ} [Fact q.Prime] {G PK Coins Ct S : Type} [CommGroup G]
open Foundations.ThresholdDKGPublicSim

theorem solution (g : G) (hg : g^q=1) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (L : Finset (Fin N)) (board : PMF S) (prior : S → Vec q k)
    (coins : S → PMF (Fin N → Coins)) :
    (board.bind fun s => (coins s).bind fun r => (uniformOfFintype (Vec q k)).map fun c =>
      let total := c+prior s
      (s,commit g total,(fun j : L => share total (x j)),masked g pk x enc L c r)) =
    (uniformOfFintype (Vec q k)).bind (fun total => board.bind fun s => (coins s).map fun r =>
      let C := commit g total
      let a := fun j : L => share total (x j)
      (s,C,a,publicProposal pk enc L C (commit g (prior s)) a (fun j => share (prior s) (x j)) r)) := by
  apply Foundations.ThresholdDKGPublicSim.ideal_view (g:=g) (hg:=hg) (pk:=pk) (x:=x) (enc:=enc) (L:=L) (board:=board) (prior:=prior) (coins:=coins) <;> assumption
