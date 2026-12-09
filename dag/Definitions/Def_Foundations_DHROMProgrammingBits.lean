import Definitions.Def_Foundations_DHROMHitBits

/-! # Programming a DH coordinate in the random-oracle model
The bound averages over both fresh exponents before choosing an inverter.
It applies to the static and ephemeral placements of the shared secret. -/
namespace Foundations.DHROMProgrammingBits
open SigabaNeo Cslib ROM DLog DHSigncryptionROM DHROMChallengeInversion
open scoped ENNReal

noncomputable def mix {α : Type} (G : GroupDesc) (F : ℕ → ℕ → PMF α) :=
  G.expLaw.bind fun a => G.expLaw.bind (F a)
noncomputable def avg (G : GroupDesc) (f : ℕ → ℝ) :=
  ∑ i : G.Exp,((Probability.PMF.uniformOfFintype G.Exp) i).toReal*f i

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

noncomputable def words (h : ROM.Params) (G : GroupDesc) (A : Machine 1)
    (st : ℕ → ℕ → State) (a b : ℕ) :=
  (A.runWith (fun q => ROM.hash h true q.2) (encodeTuple [G.elt a,G.elt b]) (st a b)).map Prod.fst

theorem gap (h : ROM.Params) (G : GroupDesc) (A : Machine 1) (pre post : ℕ → ℕ → List Word)
    (y : ℕ → ℕ → Word) (valid : ∀ a b,(encodeTuple (pre a b++shared G a b::post a b)).length≤h.maxInput) :
    let x := fun a b => encodeTuple (pre a b++shared G a b::post a b)
    let before := mix G (words h G A (fun _ _ => empty))
    let after := mix G (words h G A (fun a b => program (record false empty (x a b)) (x a b) (y a b)))
    |(before [true]).toReal-(after [true]).toReal|≤
      prob (rows h A G) (fun r => coordinateAt G pre post r∈r.2.2) := by
  intro x before after
  rw [←PMF.toOuterMeasure_apply_singleton,←PMF.toOuterMeasure_apply_singleton]
  unfold before after mix rows prob
  rw [one,one,one]
  apply weighted
  intro a
  rw [one,one,one]
  apply weighted
  intro b
  simp only [PMF.toOuterMeasure_apply_singleton,logLaw,PMF.toOuterMeasure_map_apply]
  exact programming_difference h _ (y a b) _ (valid a b) A

theorem bits : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (sec : ℕ) (A : Machine 1)
    (pre post : ℕ → ℕ → List Word) (y : ℕ → ℕ → Word) (slot : ℕ),
    (∀ a b,(pre a b).length=slot) →
    (∀ a b,(encodeTuple (pre a b++shared G a b::post a b)).length≤h.maxInput) →
    ICDH G sec ∨ I2CDH G sec →
    let x := fun a b => encodeTuple (pre a b++shared G a b::post a b)
    let before := mix G (words h G A (fun _ _ => empty))
    let after := mix G (words h G A (fun a b => program (record false empty (x a b)) (x a b) (y a b)))
    WinBits sec (A.time*(K*(1+h.maxInput+h.outLen+A.cost+slot)^d))
      |(before [true]).toReal-(after [true]).toReal| := by
  obtain ⟨K,d,cost⟩ := DHROMHitBits.bound
  refine ⟨K,d,?_⟩
  intro h G sec A pre post y slot field valid hard
  exact (mul_le_mul_of_nonneg_left (gap h G A pre post y valid) (by positivity : 0≤(2:ℝ)^sec)).trans
    (cost h G sec A pre post slot field hard)
end Foundations.DHROMProgrammingBits
