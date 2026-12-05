import Definitions.Def_Foundations_ThresholdDKGAggregate

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo ThresholdElGamalFull ThresholdFeldmanSharing ThresholdDealerSharing PrimeShamirTapeSchemes Foundations.ThresholdDKGAggregate
open scoped ENNReal

theorem solution {q k n m : ℕ} [Fact q.Prime] {G PK SK Coins Ct : Type} [CommGroup G] {w : ℕ} (hw : 2*q≤2^w) (g : G) (hg : g^q=1) (inj : Function.Injective (power (q := q) g))
    (pk : Fin n → PK) (sk : Fin n → SK) (x : Fin n → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (dec : SK → Ct → ZMod q)
    (correct : ∀ i a r,dec (sk i) (enc (pk i) a r)=a) (ts : Fin m → Proposal n k G Ct)
    (accepted : ∀ j,relation g pk x enc (ts j))
    (inGroup : ∀ j l,∃ a : ZMod q,(ts j).commitment l=power g a) :
    ∃ c : Fin m → Fin k → ZMod q, (∀ j,(ts j).commitment=commit g (c j)) ∧
      (∀ i,(recovery w (fun _ : Fin m => (1:ZMod q))).run
        (pack w (fun j => dec (sk i) ((ts j).ciphertext i))) =
        PMF.pure (toBits w (share (∑ j,c j) (x i)).val)) ∧
      (recovery w (fun _ : Fin m => (1:ZMod q))).cost ≤
        1000000000000000000*(w*m+PrimeShamirTape.work w (w*m) 1 0+10)^3 := by
  exact Foundations.ThresholdDKGAggregate.aggregate hw g hg inj pk sk x enc dec correct ts accepted inGroup
