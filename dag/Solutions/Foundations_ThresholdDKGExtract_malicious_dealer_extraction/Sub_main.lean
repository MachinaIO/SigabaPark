import Definitions.Def_Foundations_ThresholdDKGExtract

open Foundations
open Foundations.ThresholdDKGExtract
open Polynomial ThresholdDealerSharing ThresholdFeldmanSharing ThresholdElGamalFull
variable {q k N : ℕ} [Fact q.Prime] {G PK SK Coins Ct : Type} [CommGroup G]
open Foundations.ThresholdDKGExtract

theorem solution (g : G) (hg : g^q=1) (hinj : Function.Injective (power (q:=q) g))
    (pk : Fin N → PK) (x : Fin N → ZMod q) (idx : Fin k → Fin N) (hx : Function.Injective (x ∘ idx))
    (sk : Fin k → SK) (enc : PK → ZMod q → Coins → Ct) (dec : SK → Ct → ZMod q)
    (hc : ∀ j a r, dec (sk j) (enc (pk (idx j)) a r)=a) (t : Proposal N k G Ct)
    (ht : relation g pk x enc t) (inGroup : ∀ j, ∃ a : ZMod q,t.commitment j=power g a) :
    t.commitment=commit g (extract x idx sk dec t) ∧
    ∀ j,dec (sk j) (t.ciphertext (idx j))=share (extract x idx sk dec t) (x (idx j)) := by
  apply Foundations.ThresholdDKGExtract.reconstruct (g:=g) (hg:=hg) (hinj:=hinj) (pk:=pk) (x:=x) (idx:=idx) (hx:=hx) (sk:=sk) (enc:=enc) (dec:=dec) (hc:=hc) (t:=t) (ht:=ht) (inGroup:=inGroup) <;> assumption
