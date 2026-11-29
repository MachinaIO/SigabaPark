import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientBasisOrbits

/-! Exchange bases and their permutations give a larger actual reconstruction multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset AffineCoefficientPartition RawPrefixOccupancy CenteredPrefixOccupancy
open scoped Classical

/-- Actual tuples have at least (1+2(h-r))r! admissible reconstruction encodings. -/
theorem reconstruction_encoding_count_ge_exchanges {h r : ℕ}
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : e ∈ slackRankFamily h r) :
    (1 + 2 * (h-r)) * r.factorial ≤ ((admissibleEncodings h r).filter
      (fun q ↦ reconstructs q.1 q.2 e)).card := by
  obtain ⟨a,c,hi,hn,hb,hrec⟩ := slack_rank_exists_reconstruction e he
  let p : CoefficientEncoding h r := (a,c)
  have hp : p ∈ admissibleEncodings h r := mem_filter.mpr ⟨mem_univ _,hi,hn,hb⟩
  have hex := fun x : ValidBasisExchange p ↦ exists_exchange_encoding p hp x e hrec
  choose d hd using hex
  let q : Option (ValidBasisExchange p) → CoefficientEncoding h r := fun x ↦
    match x with
    | none => p
    | some x => (exchangeEmbedding p.1 x.1.1 x.1.2 x.2.1, d x)
  have hqm (x) : q x ∈ admissibleEncodings h r := by
    cases x with
    | none => exact hp
    | some x => exact (hd x).1
  have hqr (x) : reconstructs (q x).1 (q x).2 e := by
    cases x with
    | none => exact hrec
    | some x => exact (hd x).2
  have hqs : Function.Injective (fun x ↦ univ.map (q x).1) := by
    intro x y H
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        change univ.map p.1 = univ.map (exchangeEmbedding p.1 y.1.1 y.1.2 y.2.1) at H
        rw [exchangeEmbedding_map] at H
        exact False.elim (exchangedBasisSet_ne_original p.1 y.1.1 y.1.2 y.2.1 H.symm)
    | some x =>
      cases y with
      | none =>
        change univ.map (exchangeEmbedding p.1 x.1.1 x.1.2 x.2.1) = univ.map p.1 at H
        rw [exchangeEmbedding_map] at H
        exact False.elim (exchangedBasisSet_ne_original p.1 x.1.1 x.1.2 x.2.1 H)
      | some y =>
        change univ.map (exchangeEmbedding p.1 x.1.1 x.1.2 x.2.1) =
          univ.map (exchangeEmbedding p.1 y.1.1 y.1.2 y.2.1) at H
        simp only [exchangeEmbedding_map] at H
        exact congrArg some (validBasisExchange_set_injective p H)
  apply le_trans _ (reconstruction_encoding_count_ge_orbits q hqs hqm e hqr)
  apply Nat.mul_le_mul_right
  rw [Fintype.card_option]
  have H := validBasisExchange_card_ge p hp
  omega

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.reconstruction_encoding_count_ge_exchanges
