import Definitions.Def_Foundations_BLSAggregateROM
import Definitions.Def_Foundations_Pairing_Target

/-! # Correctness and uniqueness of aggregate BLS verification

The list counts repeated entries with multiplicity. Both hash conventions
use the actual target multiplication in the verifier. -/
namespace Foundations.BLSAggregateROM
open SigabaNeo Cslib Pairing BLSGroupROM BLSArithmetic ROM

variable {I : Type} (P : Certified.Params)

noncomputable def contribution (pop : Bool) (H : Hash (I := I) P) (entry : Key P × I) : ℕ :=
  (digest P pop H entry.1 entry.2).val * (exponentOf P entry.1).val

theorem honest_signature (a r : Scalar P) (sig : Word) :
    Accepts P a r sig ↔ sig = P.val.g1 (r.val*a.val%P.val.q) :=
  verification_iff P (Target.faithful P) a r sig

theorem product_power (a b : ℕ) :
    P.val.mul (P.val.pow P.val.gtGen a) (P.val.pow P.val.gtGen b) =
      P.val.pow P.val.gtGen (a+b) := by
  have hp := (Params.primes_of_check P.property.1).1.pos
  apply Target.image_injective P.val (Target.reduced_mul _ hp _ _) (Target.reduced_pow _ hp _ _)
  simp only [Target.image_mul _ hp,Target.image_pow _ hp,pow_add]

theorem rhs_power (pop : Bool) (H : Hash (I := I) P) (entries : List (Key P × I)) :
    rhs P pop H entries = P.val.pow P.val.gtGen ((entries.map (contribution P pop H)).sum) := by
  let step := fun (z : Ext) (km : Key P × I) =>
    P.val.mul z (P.val.pair (point P (digest P pop H km.1 km.2).val)
      (P.val.smul2 (exponentOf P km.1).val P.val.gen2))
  have loop (es : List (Key P × I)) (a : ℕ) :
      es.foldl step (P.val.pow P.val.gtGen a) =
      P.val.pow P.val.gtGen (a+(es.map (contribution P pop H)).sum) := by
    induction es generalizing a with
    | nil => simp
    | cons e es ih =>
      have he := P.property.2 (digest P pop H e.1 e.2) (exponentOf P e.1)
      change P.val.pair (point P _) _ = P.val.pow _ (contribution P pop H e) at he
      simp only [List.foldl_cons,step,he,product_power,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  have hp := (Params.primes_of_check P.property.1).1.pos
  have hz : P.val.lift 1 = P.val.pow P.val.gtGen 0 := by
    apply Target.image_injective _ (Target.reduced_one _ hp) (Target.reduced_pow _ hp _ _)
    simp [Target.image_one,Target.image_pow _ hp]
  change entries.foldl step _ = _
  rw [hz,loop,zero_add]

theorem aggregate_verification_iff (pop : Bool) (H : Hash (I := I) P)
    (entries : List (Key P × I)) (sig : Word) :
    aggregateAccepts P pop H entries sig ↔
      sig = P.val.g1 ((entries.map (contribution P pop H)).sum % P.val.q) := by
  have hq := (Params.primes_of_check P.property.1).2
  let one : Scalar P := ⟨1,hq.one_lt⟩
  have left (s : Scalar P) : P.val.pair (point P s.val) P.val.gen2 =
      P.val.pow P.val.gtGen s.val := by
    simpa only [point,one,gen2_one,Nat.mul_one] using P.property.2 s one
  simp only [aggregateAccepts,left,rhs_power,Target.powers_eq_iff _ P.property.1]
  constructor
  · rintro ⟨s,hs,he⟩
    rw [Nat.mod_eq_of_lt s.isLt] at he
    rw [hs,he]
  · intro he
    exact ⟨⟨_,Nat.mod_lt _ hq.pos⟩,he,Nat.mod_mod _ _⟩

/-- With explicit repeated entries the multiplicity can vanish modulo q.
This gives a signature on q repetitions without a signing query. -/
theorem repeated_identity (pop : Bool) (H : Hash (I := I) P) (e : Key P × I) :
    aggregateAccepts P pop H (List.replicate P.val.q e) (P.val.g1 0) := by
  rw [aggregate_verification_iff]
  simp [List.sum_replicate,Nat.mul_mod]

end Foundations.BLSAggregateROM
