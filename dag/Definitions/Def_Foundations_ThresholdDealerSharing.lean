import Definitions.Def_Foundations_ThresholdFeldmanSharing

/-! §22.4.2.1–3. The VESS relation binds every recipient's ciphertext to a
single public vector of coefficient commitments. A sealed bulletin-board
selection of more dealers than corrupt parties contains an honest dealer.
A fresh uniform coefficient vector added to an independent aggregate keeps
the complete sum uniform. -/
namespace Foundations.ThresholdDealerSharing
open Foundations.ThresholdFeldmanSharing Foundations.ThresholdElGamalFull
open Cslib.Probability.PMF
variable {q k N : ℕ} [Fact q.Prime] {G PK SK Coins Ct : Type} [CommGroup G]

structure Proposal (N k : ℕ) (G Ct : Type) where
  ciphertext : Fin N → Ct
  commitment : Fin k → G

def propose (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q) (enc : PK → ZMod q → Coins → Ct)
    (c : Fin k → ZMod q) (r : Fin N → Coins) : Proposal N k G Ct :=
  ⟨fun i => enc (pk i) (share c (x i)) (r i),commit g c⟩

def relation (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q) (enc : PK → ZMod q → Coins → Ct)
    (t : Proposal N k G Ct) := ∃ w : Fin N → ZMod q, ∃ r : Fin N → Coins,
    ∀ i, enc (pk i) (w i) (r i)=t.ciphertext i ∧ power g (w i)=expected t.commitment (x i)

theorem honest_relation (g : G) (hg : g^q=1) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (c : Fin k → ZMod q) (r : Fin N → Coins) :
    relation g pk x enc (propose g pk x enc c r) := by
  exact ⟨fun i => share c (x i),r,fun i => ⟨rfl,(expected_commit g hg c (x i)).symm⟩⟩

theorem accepted_decrypt (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (dec : SK → Ct → ZMod q) (sk : SK)
    (i : Fin N) (correct : ∀ w r, dec sk (enc (pk i) w r)=w) (t : Proposal N k G Ct)
    (h : relation g pk x enc t) : power g (dec sk (t.ciphertext i)) = expected t.commitment (x i) := by
  obtain ⟨w,r,hh⟩ := h
  rw [← (hh i).1,correct]
  exact (hh i).2

theorem honest_selected (K L : Finset (Fin N)) (h : L.card<K.card) : ∃ i ∈ K, i ∉ L := by
  classical
  by_contra! hn
  exact (Nat.not_le_of_gt h) (Finset.card_le_card hn)

theorem uniform_aggregate (μ : PMF (Fin k → ZMod q)) :
    μ.bind (fun c => (uniformOfFintype (Fin k → ZMod q)).map (fun r => r+c)) =
      uniformOfFintype (Fin k → ZMod q) := by
  have h (c : Fin k → ZMod q) := uniformOfFintype_map_equiv (Equiv.addRight c)
  have he (c : Fin k → ZMod q) :
      (uniformOfFintype (Fin k → ZMod q)).map (fun r => r+c) = uniformOfFintype _ := h c
  simp [he]

end Foundations.ThresholdDealerSharing
