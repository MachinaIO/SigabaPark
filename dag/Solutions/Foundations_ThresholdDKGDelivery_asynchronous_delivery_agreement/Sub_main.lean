import Definitions.Def_Foundations_ThresholdDKGDelivery

open Foundations
open Foundations.ThresholdDKGDelivery
open ThresholdDealerSharing ThresholdFeldmanSharing ThresholdElGamalFull ThresholdDKGExtract
variable {q k N : ℕ} [Fact q.Prime] {G PK SK Coins Ct : Type} [CommGroup G]
open Foundations.ThresholdDKGDelivery

theorem solution (g : G) (hg : g^q=1) (inj : Function.Injective (power (q:=q) g))
    (pk : Fin N → PK) (sk : Fin N → SK) (x : Fin N → ZMod q)
    (idx : Fin k → Fin N) (distinct : Function.Injective (x ∘ idx))
    (enc : PK → ZMod q → Coins → Ct) (dec : SK → Ct → ZMod q)
    (correct : ∀ i a r,dec (sk i) (enc (pk i) a r)=a)
    (K : Finset (Fin N)) (board : Fin N → Proposal N k G Ct)
    (accepted : ∀ j∈K,relation g pk x enc (board j))
    (inGroup : ∀ j∈K,∀ l,∃ a : ZMod q,(board j).commitment l=power g a)
    (deliver : Fin N → List (Fin N)) (complete : ∀ i,K⊆(deliver i).toFinset) :
    let coeff := fun j => extract x idx (sk ∘ idx) dec (board j)
    (∀ j∈K,(board j).commitment=commit g (coeff j)) ∧
    ∀ i, (deliver i).foldl (receive K (fun j => dec (sk i) ((board j).ciphertext i))) (∅,0) =
      (K,share (∑ j∈K,coeff j) (x i)) := by
  apply Foundations.ThresholdDKGDelivery.agreement (g:=g) (hg:=hg) (inj:=inj) (pk:=pk) (sk:=sk) (x:=x) (idx:=idx) (distinct:=distinct) (enc:=enc) (dec:=dec) (correct:=correct) (K:=K) (board:=board) (accepted:=accepted) (inGroup:=inGroup) (deliver:=deliver) (complete:=complete) <;> assumption
