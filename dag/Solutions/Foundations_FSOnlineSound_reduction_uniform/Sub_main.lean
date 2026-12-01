import Definitions.Def_Foundations_FSOnlineSound

open Foundations
open Cslib SigabaNeo ROM FSSavedRun FSHistorySound FSSoundDispatch FiatShamirROMSound FSFinalPort
open scoped ENNReal
open Foundations.FSOnlineSound

theorem solution (h : ROM.Params) (A : Machine 1) (k : ℕ) (x : Word) :
    (machine h A k).runWith (service h A (fun _ => uniformWord h.outLen)) x (empty,none) =
      (Probability.PMF.uniformOfFintype (Fin (2^k))).bind fun i =>
        (walk (O h) (client A x) empty).map (fun t => (pack t.1.1,t.1.2,pick h t i.val none)) := by
  apply FSOnlineSound.history <;> assumption
