import Definitions.Def_Foundations_FSElGamalBatch
import CslibFrontier.Languages.Probabilistic.Retry

/-! # Bounded retries for a parallel batch of Schnorr challenge positions
Condition on the saved prefixes and the original accepting responses. Each replay draws
a fresh challenge, resumes at one prefix and returns a response or a failure. The
failure bound counts both a failed continuation and a collision with the original
challenge. Separate slots may use different continuation laws. -/
namespace Foundations.FSMultiReplay
open SigabaNeo Cslib ROM DLog SigmaProtocol Probability OracleComp
open scoped ENNReal

abbrev Reply := Word × Option Word

def good (c : Word) (r : Reply) := r.1 ≠ c ∧ r.2.isSome
instance (c : Word) (r : Reply) : Decidable (good c r) := inferInstanceAs (Decidable (_ ∧ _))

noncomputable def row (ℓ : ℕ) (resume : Word → PMF (Option Word)) : PMF Reply :=
  (uniformWord ℓ).bind fun d => (resume d).map fun z => (d,z)

def retries {m : ℕ} (original : Fin m → Word) (fuel : ℕ) (i : Fin m) :
    OracleComp (fun _ : Fin m => Reply) (Option Reply) := retry (good (original i)) (query i) fuel

def batch {m : ℕ} (original : Fin m → Word) (fuel : ℕ) := pi (retries original fuel)

theorem per_slot (ℓ : ℕ) (resume : Word → PMF (Option Word)) (c : Word) :
    (row ℓ resume).toOuterMeasure {r | ¬good c r} ≤
      (row ℓ resume).toOuterMeasure {r | r.2=none} + 1/2^ℓ := by
  let μ := row ℓ resume
  have collisions : μ.toOuterMeasure {r | r.1=c} ≤ 1/2^ℓ := by
    change μ.toOuterMeasure (Prod.fst ⁻¹' {c}) ≤ _
    rw [← PMF.toOuterMeasure_map_apply]
    have eq : μ.map Prod.fst = uniformWord ℓ := by
      simp [μ,row,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.map,PMF.bind_const,PMF.bind_pure]
    rw [eq,PMF.toOuterMeasure_apply_singleton]
    exact BitString.uniformList_apply_le ℓ c
  have sub : {r : Reply | ¬good c r} ⊆ {r | r.2=none} ∪ {r | r.1=c} := by
    rintro ⟨d,z⟩ h
    cases z with
    | none => exact Or.inl rfl
    | some z => exact Or.inr (by simpa [good] using h)
  exact (μ.toOuterMeasure.mono sub).trans ((MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl collisions))

/-- At most one row is resumed per retry. Failure of any slot is bounded by the sum
of the per-prefix failure powers, with collision term 2 to the negative challenge length. -/
theorem miss {m : ℕ} (ℓ : ℕ) (resume : Fin m → Word → PMF (Option Word))
    (original : Fin m → Word) (fuel : ℕ) :
    (evalWith (fun i => row ℓ (resume i)) (batch original fuel)).toOuterMeasure
      {r | ∃ i, r i=none} ≤
    ∑ i, ((row ℓ (resume i)).toOuterMeasure {r | r.2=none} + 1/2^ℓ)^fuel := by
  apply (toOuterMeasure_evalWith_pi_exists_le _ (retries original fuel) (fun _ r => r=none)).trans
  apply Finset.sum_le_sum
  intro i _
  change (evalWith _ (retries original fuel i)).toOuterMeasure {none} ≤ _
  rw [PMF.toOuterMeasure_apply_singleton,retries,evalWith_retry_none,evalWith_query]
  exact pow_le_pow_left' (per_slot ℓ (resume i) (original i)) fuel

theorem slot_budget {m : ℕ} (original : Fin m → Word) (fuel : ℕ) (i : Fin m) :
    (retries original fuel i).IsQueryBounded fuel := by
  induction fuel with
  | zero => exact .pure _ _
  | succ n ih =>
    rw [retries,retry_succ,show n+1=1+n by omega]
    apply (IsCostBounded.query i).bind
    intro r
    split
    · exact .pure _ _
    · exact ih

theorem budget {m : ℕ} (original : Fin m → Word) (fuel : ℕ) :
    (batch original fuel).IsQueryBounded (m*fuel) := by
  have all {n : ℕ} (f : Fin n → OracleComp (fun _ : Fin m => Reply) (Option Reply))
      (hf : ∀ i, (f i).IsQueryBounded fuel) : (pi f).IsQueryBounded (n*fuel) := by
    induction n with
    | zero => exact .pure _ _
    | succ n ih =>
      rw [pi_succ,show (n+1)*fuel=fuel+n*fuel by ring]
      apply (hf 0).bind
      intro r
      exact (isCostBounded_map_iff ..).mpr (ih (fun i => f i.succ) (fun i => hf i.succ))
  exact all _ (slot_budget original fuel)

/-- On success the replay output belongs to the resumed row and differs from the saved
challenge. Hence the concrete Schnorr extractor decrypts the entire signed ElGamal batch. -/
theorem decrypt_on_success {m : ℕ} (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params)
    (coins fuel secret : ℕ) (hc : 2^p.chalLen ≤ P.q) (fs : Fin m → FSElGamalBatch.Fork P)
    (resume : Fin m → Word → PMF (Option Word))
    (first : ∀ i, IsChal p (fs i).c ∧ Accepting (R := Schnorr.rel P) p
      (SchnorrM.SchnorrImpl.impl P p coins) (fs i).v (fs i).t (fs i).c (fs i).z)
    (named : ∀ i d w, some w ∈ (resume i d).support →
      Accepting (R := Schnorr.rel P) p (SchnorrM.SchnorrImpl.impl P p coins) (fs i).v (fs i).t d w)
    (mem : (fun i => some ((fs i).d,some (fs i).w)) ∈
      (evalWith (fun i => row p.chalLen (resume i)) (batch (fun i => (fs i).c) fuel)).support) :
    FSElGamalBatch.batch P p coins (Schnorr.gen P ^ secret) (List.ofFn fs) =
      PMF.pure ((List.ofFn fs).map (FSElGamalBatch.decrypt P secret)) := by
  apply FSElGamalBatch.correct P hv p coins hc secret
  intro f hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  rw [support_evalWith] at mem
  have mi := (mem_supportWith_pi_iff _ _ _).mp mem i
  obtain ⟨g,inRow⟩ := mem_supportWith_retry mi
  rw [supportWith_query] at inRow
  obtain ⟨d,hd,hout⟩ := (PMF.mem_support_bind_iff ..).mp inRow
  obtain ⟨z,hz,eq⟩ := (PMF.mem_support_map_iff ..).mp hout
  obtain ⟨eqd,eqz⟩ := Prod.mk.inj eq
  subst d
  subst z
  exact ⟨(first i).1, BitString.length_of_mem_support_uniformList hd, Ne.symm g.1,
    (first i).2,named i _ _ hz⟩

end Foundations.FSMultiReplay
