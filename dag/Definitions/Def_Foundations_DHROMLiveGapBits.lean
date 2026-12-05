import Definitions.Def_Foundations_DHROMLiveProgramming

/-! # Interactive-DH bit bound for programming a ROM coordinate
The real and programmed clients retain the live decision channels from
start to finish. The single uniform inverter index is chosen before either
challenge exponent and before the native adversary's random tape. -/
namespace Foundations.DHROMLiveGapBits
open SigabaNeo Cslib ROM DLog DHSigncryptionROM
open DHROMProgrammingBits (mix avg)
open DHROMChallengeInversion (coordinateAt)
open DHROMLiveHit (rows)
open DHROMAdaptiveIdentityHit (found)
variable {k : ℕ}
private theorem one {α : Type} (G : GroupDesc) (F : ℕ → PMF α) (E : Set α) :
    ((G.expLaw.bind F).toOuterMeasure E).toReal=avg G (fun i => ((F i).toOuterMeasure E).toReal) := by
  rw [GroupDesc.expLaw,PMF.bind_map,Probability.PMF.toOuterMeasure_bind_toReal]
  rfl

private theorem weighted (G : GroupDesc) (f g h : ℕ → ℝ) (le : ∀ i,|f i-g i|≤h i) :
    |avg G f-avg G g|≤avg G h := by
  unfold avg
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (le _) ENNReal.toReal_nonneg

noncomputable def words (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (A : Machine (k+1))
    (st : ℕ → ℕ → State) (a b : ℕ) :=
  (A.runWith (DHROMDecisionHash.host (ROM.hash h true) (DHROMDecisionAdversary.decision G (e a b)))
    (encodeTuple [G.elt a,G.elt b]) (st a b,())).map Prod.fst

theorem gap (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (A : Machine (k+1))
    (pre post : ℕ → ℕ → List Word) (y : ℕ → ℕ → Word)
    (valid : ∀ a b,(encodeTuple (pre a b++shared G a b::post a b)).length≤h.maxInput) :
    let x := fun a b => encodeTuple (pre a b++shared G a b::post a b)
    let before := mix G (words h G e A (fun _ _ => empty))
    let after := mix G (words h G e A (fun a b => install empty (x a b) (y a b)))
    |(before [true]).toReal-(after [true]).toReal|≤
      prob (rows h G e A) (fun r => coordinateAt G pre post r∈r.2.2) := by
  intro x before after
  rw [←PMF.toOuterMeasure_apply_singleton,←PMF.toOuterMeasure_apply_singleton]
  unfold before after mix rows prob
  rw [one,one,one]
  apply weighted
  intro a
  rw [one,one,one]
  apply weighted
  intro b
  simp only [PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  exact DHROMLiveProgramming.gap h _ _ (y a b) _ (valid a b) A ()

theorem bits (k : ℕ) : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (sec slot : ℕ) (A : Machine (k+1)) (pre post : ℕ → ℕ → List Word) (y : ℕ → ℕ → Word),
    (∀ a b,(pre a b).length=slot) →
    (∀ a b,(encodeTuple (pre a b++shared G a b::post a b)).length≤h.maxInput) →
    (∀ B : Machine k,WinBits sec B.cost (prob (challenge G e B) (fun z => z.1=z.2))) →
    let x := fun a b => encodeTuple (pre a b++shared G a b::post a b)
    let before := mix G (words h G e A (fun _ _ => empty))
    let after := mix G (words h G e A (fun a b => install empty (x a b) (y a b)))
    WinBits sec (A.time*(K*(2+h.maxInput+h.outLen+A.cost+A.time+slot)^d)) |(before [true]).toReal-(after [true]).toReal| := by
  obtain ⟨K,d,hardness⟩ := DHROMLiveHitBits.bits k
  refine ⟨K,d,?_⟩
  intro h G e sec slot A pre post y field valid hard
  have hit : prob (rows h G e A) (fun r => coordinateAt G pre post r∈r.2.2) ≤ prob (rows h G e A) (found G slot) := by
    apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    apply PMF.toOuterMeasure_mono
    rintro ⟨a,b,l⟩ ⟨mem,_⟩
    exact ⟨pre a b,post a b,field a b,mem⟩
  exact (mul_le_mul_of_nonneg_left ((gap h G e A pre post y valid).trans hit) (by positivity : 0≤(2:ℝ)^sec)).trans
    (hardness h G e sec slot A hard)

noncomputable def Bound (k : ℕ) (e : ℕ → ℕ → Fin k → ℕ) (hardness : GroupDesc → ℕ → Prop) (K d : ℕ) : Prop :=
  ∀ (h : ROM.Params) (G : GroupDesc) (sec slot : ℕ) (A : Machine (k+1))
    (pre post : ℕ → ℕ → List Word) (y : ℕ → ℕ → Word),
    (∀ a b,(pre a b).length=slot) →
    (∀ a b,(encodeTuple (pre a b++shared G a b::post a b)).length≤h.maxInput) →
    hardness G sec →
    let x := fun a b => encodeTuple (pre a b++shared G a b::post a b)
    let before := mix G (words h G e A (fun _ _ => empty))
    let after := mix G (words h G e A (fun a b => install empty (x a b) (y a b)))
    WinBits sec (A.time*(K*(2+h.maxInput+h.outLen+A.cost+A.time+slot)^d)) |(before [true]).toReal-(after [true]).toReal|

theorem interactive : ∃ K₁ d₁ K₂ d₂ : ℕ,
    Bound 1 (fun _ b _ => b) ICDH K₁ d₁ ∧ Bound 2 (fun a b j => if j=0 then a else b) I2CDH K₂ d₂ := by
  obtain ⟨K₁,d₁,g₁⟩ := bits 1
  obtain ⟨K₂,d₂,g₂⟩ := bits 2
  exact ⟨K₁,d₁,K₂,d₂,fun h G sec slot A => g₁ h G _ sec slot A,fun h G sec slot A => g₂ h G _ sec slot A⟩
end Foundations.DHROMLiveGapBits
