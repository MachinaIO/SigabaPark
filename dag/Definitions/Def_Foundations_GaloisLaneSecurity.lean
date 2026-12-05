import Definitions.Def_Foundations_GaloisLaneCoupling
import Definitions.Def_Foundations_HashComposeHybrid

/-! Convert the stopped transcript law into an ordinary adaptive
distinguishing bound, charging collision probability under the independent
ideal transcript only. -/
namespace Foundations.GaloisLaneSecurity
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisBlockQueries GaloisConcreteField
open GaloisHashedIV GaloisVariableTranscript GaloisLaneCoupling
noncomputable def domains {t : ℕ} (h : R) (l : History t) := l.map (fun e => locus h e.1) ++ [hi zeroBits]
noncomputable def keep {t : ℕ} (h : R) (l : History t) : Option (History t) :=
  if (domains h l).Nodup then some l else none
noncomputable def full {t L : ℕ} (ask : Policy t L) (serve : Source t) : ℕ → History t → PMF (History t)
  | 0,l => PMF.pure l
  | q+1,l => (ProbComp.eval (ask l)).bind fun (v,p) => (serve v p.val).bind fun z => full ask serve q ((v,z)::l)
theorem guarded {t L : ℕ} (h : R) (ask : Policy t L) (serve : Source t) (q : ℕ) (l : History t) :
    (full ask serve q l).map (keep h) =
    if (domains h l).Nodup then stopped h ask serve q l (domains h l) else PMF.pure none := by
  induction q generalizing l with
  | zero => simp only [full,stopped,PMF.pure_map,keep];split <;> rfl
  | succ q ih =>
    simp only [full,PMF.map_bind,stopped]
    by_cases ok : (domains h l).Nodup
    · rw [if_pos ok]
      apply congrArg (PMF.bind _)
      funext req
      rcases req with ⟨v,p⟩
      by_cases hit : locus h v∈domains h l
      · simp only [hit,ite_true,ih,domains,List.map_cons,List.cons_append,List.nodup_cons,
          show locus h v∈l.map (fun e => locus h e.1) ++ [hi zeroBits] from hit,
          not_true_eq_false,false_and,ite_false,PMF.bind_const]
      · simp only [hit,ite_false]
        apply congrArg (PMF.bind _)
        funext z
        rw [ih,if_pos (show (domains h ((v,z)::l)).Nodup from List.nodup_cons.mpr ⟨hit,ok⟩)]
        rfl
    · rw [if_neg ok]
      have no (v z) : ¬ (domains h ((v,z)::l)).Nodup := fun e => ok (List.nodup_cons.mp e).2
      simp only [ih,no,ite_false,PMF.bind_const]

noncomputable def actual (t u : ℕ) (hw : t+u=128) (g : Bits → Bits) : Source t :=
  fun v p => let h := bits.symm (g zeroBits)
             PMF.pure (GaloisVariableRound.answer t u hw h (initial h v) p (bits.symm ∘ g))
abbrev Flagged (t : ℕ) := History t × Bool
noncomputable def mark {t : ℕ} (h : R) (l : History t) : Flagged t := (l,decide (domains h l).Nodup)
def good {t : ℕ} (z : Flagged t) : Option (History t) := if z.2 then some z.1 else none
theorem marks {t : ℕ} (h : R) : good ∘ (mark (t:=t) h) = keep h := by funext l; simp [Function.comp_def,good,mark,keep]

noncomputable def keyed {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) (D : PMF (Bits → Bits)) :=
  D.bind fun g => (full ask (actual t u hw g) q []).map (mark (bits.symm (g zeroBits)))
noncomputable def independent {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :=
  (uniformOfFintype R).bind fun h => (full ask (ideal t u hw) q []).map (mark h)

theorem common {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :
    (keyed u hw ask q (uniformOfFintype _)).map good=(independent u hw ask q).map good := by
  simp only [keyed,independent,PMF.map_bind,PMF.map_comp,marks,guarded]
  have safe (h : R) : (domains (t:=t) h []).Nodup := by simp [domains]
  simp only [safe,ite_true]
  exact GaloisLaneCoupling.starts u hw ask q

theorem distance {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) (E : History t → Prop) :
    let r := keyed u hw ask q (uniformOfFintype _)
    let i := independent u hw ask q
    |prob r (fun z => E z.1)-prob i (fun z => E z.1)| ≤ prob i (fun z => z.2=false) := by
  intro r i
  apply HashComposeHybrid.difference r i {z | z.2=false} {z | E z.1}
  rintro ⟨l,b⟩ hb
  cases b with
  | false => exact False.elim (hb rfl)
  | true =>
    have eq := congrArg (fun μ : PMF (Option (History t)) => μ.toOuterMeasure {some l}) (common u hw ask q)
    change (r.map good).toOuterMeasure _=(i.map good).toOuterMeasure _ at eq
    have pre : good ⁻¹' {some l} = {(l,true)} := by
      ext z
      obtain ⟨x,b⟩ := z
      cases b <;> simp [good]
    rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply,pre,PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton] at eq
    exact eq
end Foundations.GaloisLaneSecurity
