import Definitions.Def_Foundations_AdaptiveOTPrivacy

/-! Boneh–Shoup §11.6.4, p. 457. A malicious sender selects its ciphertext
from its full view. In the substituted-key branch of a correct-or-random
OPRF the replacement key is independent conditional on that view. Replacing
the actual receiver's decryption by rejection costs one AE integrity term.
Adaptive composition includes the OPRF simulation error at each invocation. -/
namespace Foundations.OTMaliciousSender
open SigabaNeo Cslib AdaptiveOTSessions
open scoped ENNReal
abbrev W := List Bool

def result (p : Cipher.Params) (r : W × W) : Option W :=
  if AE.AcceptsMsg p r then some r.2 else none

noncomputable def failure (p : Cipher.Params) (L : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((forgeryCost L : ℝ)/2^p.secBits)

theorem random_reject (p : Cipher.Params) (I : Impl AE.sig) (hi : AE.CISecure p I)
    (c : W) (L : ℕ) (hl : c.length≤L) :
    Probability.CloseTo ((uniformWord p.keyLen).bind fun k => (AE.dec p I k c).map (result p))
      (PMF.pure none) (failure p L) := by
  let μ := (uniformWord p.keyLen).bind fun k => (AE.dec p I k c).map (result p)
  have bad : μ.toOuterMeasure {r | r≠none} = (wrongKey p I c).toOuterMeasure {b | b=true} := by
    simp only [μ,wrongKey,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_map_apply]
    congr 1
    funext k
    congr 2
    ext r
    simp [result,Set.preimage] 
  have h := wrong_key_bits p I hi c
  have hcost : forgeryCost c.length≤forgeryCost L := by unfold forgeryCost;gcongr;exact Nat.size_le_size (by omega)
  have hreal : (μ.toOuterMeasure {r | r≠none}).toReal ≤ (forgeryCost L : ℝ)/2^p.secBits := by
    rw [bad,le_div_iff₀ (by positivity),mul_comm]
    exact h.trans (by exact_mod_cast hcost)
  have bound : μ.toOuterMeasure {r | r≠none} ≤ failure p L := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one μ _))]
    exact ENNReal.ofReal_le_ofReal hreal
  intro E
  by_cases he : none ∈ E
  · exact (ElGamal.outer_le_one μ E).trans (by simp [PMF.toOuterMeasure_pure_apply,he])
  · apply (μ.toOuterMeasure.mono (show E ⊆ {r | r ≠ none} from fun r hr h => he (h ▸ hr))).trans
    exact bound.trans le_add_self

noncomputable def delivered {V : Type} (p : Cipher.Params) (I : Impl AE.sig) (ct : V → W)
    (z : V × Bool × W) := (AE.dec p I z.2.2 (ct z.1)).map fun r => (z.1,result p r)

noncomputable def keyLaw {V : Type} (p : Cipher.Params) (key : W) (choices : PMF (V × Bool)) :=
  choices.bind fun v => (if v.2 then PMF.pure key else uniformWord p.keyLen).map fun k => (v.1,v.2,k)

noncomputable def ideal {V : Type} (p : Cipher.Params) (I : Impl AE.sig) (key : W)
    (ct : V → W) (choices : PMF (V × Bool)) :=
  choices.bind fun v => if v.2 then delivered p I ct (v.1,true,key) else PMF.pure (v.1,none)

theorem session {V : Type} (p : Cipher.Params) (I : Impl AE.sig) (hi : AE.CISecure p I)
    (ct : V → W) (L : ℕ) (hl : ∀ v, (ct v).length≤L) (key : W) (choices : PMF (V × Bool))
    (real : PMF (V × Bool × W)) (ε : ℝ≥0∞) (hs : Probability.CloseTo real (keyLaw p key choices) ε) :
    Probability.CloseTo (real.bind (delivered p I ct)) (ideal p I key ct choices) (ε+failure p L) := by
  apply (hs.bind_left (delivered p I ct)).trans
  rw [keyLaw,PMF.bind_bind]
  apply Probability.CloseTo.bind_right
  rintro ⟨v,b⟩ _
  cases b
  · have hr := (random_reject p I hi (ct v) L (hl v)).map (Prod.mk v)
    simpa [delivered,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def] using hr
  · simp only [if_true,PMF.pure_map,PMF.pure_bind]
    exact (Probability.CloseTo.refl _).mono (by positivity)

theorem adaptive {V X : Type} (p : Cipher.Params) (I : Impl AE.sig) (hi : AE.CISecure p I)
    (ct : X → V → W) (L : ℕ) (hl : ∀ x v, (ct x v).length≤L) (key : X → W)
    (choices : X → PMF (V × Bool)) (real : X → PMF (V × Bool × W)) (ε : ℝ≥0∞)
    (hs : ∀ x, Probability.CloseTo (real x) (keyLaw p (key x) (choices x)) ε)
    (advance : X → V × Option W → PMF X) (T : ℕ) (x : X) :
    Probability.CloseTo
      (sessions (fun x => ((real x).bind (delivered p I (ct x))).bind (advance x)) T x)
      (sessions (fun x => (ideal p I (key x) (ct x) (choices x)).bind (advance x)) T x)
      (T*(ε+failure p L)) := by
  apply adaptive_loss
  intro z
  exact (session p I hi (ct z) L (hl z) (key z) (choices z) (real z) ε (hs z)).bind_left (advance z)

end Foundations.OTMaliciousSender
