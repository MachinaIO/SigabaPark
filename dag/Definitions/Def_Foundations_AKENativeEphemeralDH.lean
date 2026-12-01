import Definitions.Def_Foundations_DHROMLiveHitBits
import Definitions.Def_Foundations_AKEROMResponder

/-! # Native ICDH and two-port DH bounds on AKE public transcript queries
The challenge elements occupy the two ephemeral public fields of the hash
input. At termination a clocked two-stage reader selects a public query and
its ephemeral shared element. The static keys, mixed coordinate, and AKE5
identities may vary adaptively across all queries.
-/
namespace Foundations.AKENativeEphemeralDH
open SigabaNeo Cslib ROM DLog DHSigncryptionROM AKEPartner
open DHROMChallengeInversion (Row)

def occurrence (five : Bool) (G : GroupDesc) (r : Row) := ∃ mixed left right idP idQ,
  encodeTuple ([mixed,shared G r.1 r.2.1,left,G.elt r.1,right,G.elt r.2.1]++
    (if five then [idP,idQ] else []))∈r.2.2

theorem field (five : Bool) (G : GroupDesc) (r : Row) (hit : occurrence five G r) :
    DHROMAdaptiveIdentityHit.found G 1 r := by
  obtain ⟨mixed,left,right,p,q,h⟩ := hit
  exact ⟨[mixed],[left,G.elt r.1,right,G.elt r.2.1]++(if five then [p,q] else []),rfl,h⟩

theorem selected {k : ℕ} (five : Bool) (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (A : Machine (k+1)) :
    ∃ j≤A.time, prob (DHROMLiveHit.rows h G e A) (occurrence five G) ≤
      A.time*prob (challenge G e (DHROMLiveHit.inverter h A j 1)) (fun r => r.1=r.2) := by
  obtain ⟨j,hj,b⟩ := DHROMLiveHit.loss h G e A 1
  refine ⟨j,hj,le_trans ?_ b⟩
  unfold prob
  exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.OuterMeasure.mono _ (field five G ·))

theorem primitive (k : ℕ) : ∃ K d : ℕ,∀ (five : Bool) (h : ROM.Params) (G : GroupDesc)
    (e : ℕ → ℕ → Fin k → ℕ) (bits : ℕ) (A : Machine (k+1)),
    (∀ B : Machine k, WinBits bits B.cost (prob (challenge G e B) (fun r => r.1=r.2))) →
    WinBits bits (A.time*(K*(2+h.maxInput+h.outLen+A.cost+A.time+1)^d))
      (prob (DHROMLiveHit.rows h G e A) (occurrence five G)) := by
  obtain ⟨K,d,b⟩ := DHROMLiveHitBits.bits k
  refine ⟨K,d,?_⟩
  intro five h G e bits A hard
  have full := b h G e bits 1 A hard
  have sub : prob (DHROMLiveHit.rows h G e A) (occurrence five G) ≤
      prob (DHROMLiveHit.rows h G e A) (DHROMAdaptiveIdentityHit.found G 1) := by
    unfold prob
    exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.OuterMeasure.mono _ (field five G ·))
  exact (mul_le_mul_of_nonneg_left sub (by positivity : 0≤(2:ℝ)^bits)).trans full

end Foundations.AKENativeEphemeralDH
