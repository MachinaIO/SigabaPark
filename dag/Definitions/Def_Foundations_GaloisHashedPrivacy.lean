import Definitions.Def_Foundations_GaloisLaneRisk

/-! Real-block-cipher adaptive transcript security for nonempty hashed IVs
and arbitrary tag truncation. The adversary can mix packet sizes and IV
lengths and select each next packet using the entire transmitted prefix. -/
namespace Foundations.GaloisHashedPrivacy
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisBlockQueries GaloisConcreteField
open GaloisHashedIV GaloisVariableTranscript GaloisLaneCoupling GaloisLaneSecurity GaloisLaneRisk
open GaloisPRFObserver (observed)

theorem effects {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (g : Bits → Bits)
    (test : History t → Bool) (q : ℕ) (l : History t) :
    transcript u hw ask (fun z => pure (test z)) g q l =
    (full ask (actual t u hw g) q l).map test := by
  induction q generalizing l with
  | zero => simp [transcript,full,ProbComp.eval_pure]
  | succ q ih =>
    simp only [transcript,full,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext req
    rcases req with ⟨v,p⟩
    simp only [actual,PMF.pure_bind,ih,PMF.map_bind]
    rfl

theorem law {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ)
    (D : PMF (Bits → Bits)) (test : History t → Bool) :
    success u hw ask (fun l => pure (test l)) q D=prob (keyed u hw ask q D) (fun z => test z.1=true) := by
  unfold success prob keyed
  simp only [effects]
  let M := D.bind (fun g => full ask (actual t u hw g) q [])
  have he : (D.bind (fun g => (full ask (actual t u hw g) q []).map (mark (bits.symm (g zeroBits))))).map Prod.fst=M := by
    simp only [PMF.map_bind,PMF.map_comp,show ∀ h : R, Prod.fst ∘ mark (t:=t) h=id from fun _ => rfl,PMF.map_id,M]
  have H := congrArg (fun m : PMF (History t) => m.toOuterMeasure {l | test l=true}) he
  rw [PMF.toOuterMeasure_map_apply] at H
  rw [← PMF.map_bind,PMF.toOuterMeasure_map_apply]
  exact (congrArg ENNReal.toReal H).symm

theorem from_risk {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (test : History t → Bool)
    (q B s k : ℕ) (I : Impl BlockCipher.sig)
    (bad : prob (independent u hw ask q) (fun z => z.2=false) ≤ ((q+1).choose 2:ℝ)*rate B) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := program u hw ask (fun l => pure (test l)) q []
    let N := q*(L+2)
    a.IsQueryBounded N ∧
      |success u hw ask (fun l => pure (test l)) q D-
        prob (full ask (ideal t u hw) q []) (fun z => test z=true)| ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+
        (N.choose 2:ℝ)/2^128+((q+1).choose 2:ℝ)*rate B := by
  intro D a N
  obtain ⟨n,h⟩ := GaloisVariableTranscript.switch u hw ask (fun l => pure (test l)) q s k I
  refine ⟨n,?_⟩
  have independent_law : (independent u hw ask q).map Prod.fst=full ask (ideal t u hw) q [] := by
    simp [PMF.map_id,independent,PMF.map_bind,PMF.map_comp,show ∀ h : R, Prod.fst ∘ mark (t:=t) h=id from fun _ => rfl]
  have eq := congrArg (fun m : PMF (History t) => m.toOuterMeasure {l | test l=true}) independent_law
  rw [PMF.toOuterMeasure_map_apply] at eq
  have d := (distance u hw ask q (fun l => test l=true)).trans bad
  rw [← law u hw ask q _ test] at d
  have ee : prob (independent u hw ask q) (fun z => test z.1=true)=prob (full ask (ideal t u hw) q []) (fun l => test l=true) := congrArg ENNReal.toReal eq
  rw [ee] at d
  exact (abs_sub_le _ _ _).trans (add_le_add h d)

theorem privacy {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (test : History t → Bool)
    (q B s k : ℕ) (I : Impl BlockCipher.sig)
    (valid : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,Valid B v) ∧ l.length≤q) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := program u hw ask (fun l => pure (test l)) q []
    let N := q*(L+2)
    a.IsQueryBounded N ∧
      |success u hw ask (fun l => pure (test l)) q D-
        prob (full ask (ideal t u hw) q []) (fun z => test z=true)| ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+
        (N.choose 2:ℝ)/2^128+((q+1).choose 2:ℝ)*rate B := by
  exact from_risk u hw ask test q B s k I (bounded u hw ask q B valid)

end Foundations.GaloisHashedPrivacy
