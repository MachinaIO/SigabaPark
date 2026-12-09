import Definitions.Def_Foundations_ThresholdDealerSharing

open Foundations.ThresholdDealerSharing Foundations.ThresholdFeldmanSharing Foundations.ThresholdElGamalFull Cslib.Probability.PMF

theorem solution {q k N : ℕ} [Fact q.Prime] {G PK SK Coins Ct : Type} [CommGroup G] (g : G) (hg : g^q=1)
    (pk : Fin N → PK) (x : Fin N → ZMod q) (enc : PK → ZMod q → Coins → Ct) (dec : SK → Ct → ZMod q) :
    (∀ c : Fin k → ZMod q, ∀ r, relation g pk x enc (propose g pk x enc c r)) ∧
    (∀ (i : Fin N) (sk : SK), (∀ w r, dec sk (enc (pk i) w r)=w) → ∀ t : Proposal N k G Ct,
      relation g pk x enc t → power g (dec sk (t.ciphertext i))=expected t.commitment (x i)) ∧
    (∀ K L : Finset (Fin N), L.card<K.card → ∃ i ∈ K, i ∉ L) ∧
    (∀ μ : PMF (Fin k → ZMod q), μ.bind (fun c => (uniformOfFintype (Fin k → ZMod q)).map
      (fun r => r+c)) = uniformOfFintype (Fin k → ZMod q)) := by
  exact ⟨honest_relation g hg pk x enc,fun i sk h t ht => accepted_decrypt g pk x enc dec sk i h t ht,
    honest_selected,uniform_aggregate⟩
