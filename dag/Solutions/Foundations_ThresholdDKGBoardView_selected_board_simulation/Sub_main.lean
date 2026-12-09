import Definitions.Def_Foundations_ThresholdDKGBoardView

open Foundations
open Foundations.ThresholdDKGBoardView
open Cslib.Probability.PMF ThresholdFeldmanSharing ThresholdDealerSharing ThresholdDKGPublicSim
variable {q k N h : ℕ} [Fact q.Prime] {G PK Coins Ct S : Type} [CommGroup G]
variable (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q) (enc : PK → ZMod q → Coins → Ct)
variable (L : Finset (Fin N))
open Foundations.ThresholdDKGBoardView

theorem solution (hg : g^q=1) (s : PMF S) (coins : S → PMF (CoinsAt h N Coins))
    (malicious : S → Vec q k) :
    let board := sealed (k:=k) (q:=q) s coins
    (board.bind fun y => (uniformOfFintype (Vec q k)).map fun c =>
      let total := c+prior malicious y
      expose g pk x enc L y (commit g total) (fun j => share total (x j))
        (masked g pk x enc L c (y.2.2 none))) =
    (uniformOfFintype (Vec q k)).bind (fun total => board.map (fun y =>
      let C := commit g total
      let a := fun j : L => share total (x j)
      let sum := prior malicious y
      expose g pk x enc L y C a (publicProposal pk enc L C (commit g sum) a
        (fun j => share sum (x j)) (y.2.2 none)))) := by
  apply Foundations.ThresholdDKGBoardView.all_views (hg:=hg) (s:=s) (coins:=coins) (malicious:=malicious) <;> assumption
