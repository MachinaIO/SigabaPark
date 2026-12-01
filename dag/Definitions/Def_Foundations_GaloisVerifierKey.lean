import Definitions.Def_Foundations_GaloisShortLane

/-! The challenger may use the private GHASH key in its final verification
predicate. The packet policy continues to see transmitted data only. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisVerifierKey
open SigabaNeo Cslib Probability.PMF GaloisPolynomial GaloisConcreteField GaloisBlockQueries
open GaloisVariableTranscript GaloisLaneCoupling GaloisLaneSecurity GaloisLaneRisk GaloisShortLane

abbrev Data (t : ℕ) := R × Flagged t
noncomputable def sampled {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :=
  (uniformOfFintype (Bits → Bits)).bind fun g =>
  let h := bits.symm (g zeroBits)
  (full ask (actual t u hw g) q []).map fun l => (h,mark h l)

noncomputable def deferred {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :=
  (uniformOfFintype R).bind fun h => (full ask (ideal t u hw) q []).map fun l => (h,mark h l)

def expose {t : ℕ} (z : Data t) := (z.1,good z.2)

theorem filtered {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :
    (sampled u hw ask q).map expose = (deferred u hw ask q).map expose := by
  have step (D : PMF (History t)) (h : R) :
      (D.map fun l => (h,mark h l)).map expose = (D.map (keep h)).map (h,·) := by
    simp only [PMF.map_comp]
    apply congrArg (PMF.map · D)
    funext l
    exact congrArg (h,·) (congrFun (marks h) l)
  simp only [sampled,deferred,PMF.map_bind,step,GaloisLaneSecurity.guarded,
    show ∀ h : R,(domains (t:=t) h []).Nodup from fun h => by simp [domains],ite_true]
  exact GaloisLaneCoupling.retains u hw ask q

theorem compare {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q B : ℕ)
    (admit : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,ValidMixed B v) ∧ l.length≤q)
    (E : R → History t → Prop) :
    |prob (sampled u hw ask q) (fun z => E z.1 z.2.1)-prob (deferred u hw ask q) (fun z => E z.1 z.2.1)| ≤
      ((q+1).choose 2:ℝ)*rate B := by
  let r := sampled u hw ask q
  let i := deferred u hw ask q
  have h := HashComposeHybrid.difference r i {z | z.2.2=false} {z | E z.1 z.2.1} (by
    rintro ⟨k,l,b⟩ hb
    cases b with
    | false => exact False.elim (hb rfl)
    | true =>
      have eq := congrArg (fun μ : PMF (R × Option (History t)) => μ.toOuterMeasure {(k,some l)}) (filtered u hw ask q)
      change (r.map expose).toOuterMeasure _=(i.map expose).toOuterMeasure _ at eq
      have pre : expose ⁻¹' {(k,some l)} = {(k,l,true)} := by
        ext z
        obtain ⟨y,x,b⟩ := z
        cases b <;> simp [expose,good]
      rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply,pre,PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton] at eq
      exact eq)
  apply h.trans
  have e : i.map Prod.snd = independent u hw ask q := by simp only [i,deferred,independent,PMF.map_bind,PMF.map_comp,Function.comp_def]
  have m := congrArg (fun μ : PMF (Flagged t) => μ.toOuterMeasure {z | z.2=false}) e
  rw [PMF.toOuterMeasure_map_apply] at m
  exact (congrArg ENNReal.toReal m).le.trans (for_policy u hw ask q B (ValidMixed B) (pair B) (reserved B) admit)
end Foundations.GaloisVerifierKey
