import Definitions.Def_Foundations_GaloisReservedGame
import Definitions.Def_Foundations_GaloisVerifierKey

/-! Flag each used counter lane plus the reserved primitive address, using a
separate sentinel for hashed IVs in the zero high field. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisReservedFlags
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisBlockQueries GaloisConcreteField
open GaloisVariableTranscript GaloisHashedIV
open GaloisLaneCoupling (High Source ideal)
open GaloisLaneSecurity (full actual Flagged good)
open GaloisReservedGame (lane stopped)
noncomputable def domains {t : ℕ} (h : R) (l : History t) := l.map (fun e => lane h e.1) ++ [none]
noncomputable def keep {t : ℕ} (h : R) (l : History t) : Option (History t) :=
  if (domains h l).Nodup then some l else none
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
      by_cases hit : lane h v∈domains h l
      · simp only [hit,ite_true,ih,domains,List.map_cons,List.cons_append,List.nodup_cons,
          show lane h v∈l.map (fun e => lane h e.1) ++ [none] from hit,
          not_true_eq_false,false_and,ite_false,PMF.bind_const]
      · simp only [hit,ite_false]
        apply congrArg (PMF.bind _)
        funext z
        rw [ih,if_pos (show (domains h ((v,z)::l)).Nodup from List.nodup_cons.mpr ⟨hit,ok⟩)]
        rfl
    · rw [if_neg ok]
      have no (v z) : ¬ (domains h ((v,z)::l)).Nodup := fun e => ok (List.nodup_cons.mp e).2
      simp only [ih,no,ite_false,PMF.bind_const]

noncomputable def mark {t : ℕ} (h : R) (l : History t) : Flagged t := (l,decide (domains h l).Nodup)
theorem marks {t : ℕ} (h : R) : good ∘ (mark (t:=t) h) = keep h := by funext l; simp [Function.comp_def,good,mark,keep]

noncomputable def independent {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :=
  (uniformOfFintype R).bind fun h => (full ask (ideal t u hw) q []).map (mark h)

abbrev Data (t : ℕ) := R × Flagged t
noncomputable def sampled {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) :=
  (uniformOfFintype (Bits → Bits)).bind fun g =>
  let h := bits.symm (g GaloisLaneCoupling.zeroBits)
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
  simp only [sampled,deferred,PMF.map_bind,step,GaloisReservedFlags.guarded,
    show ∀ h : R,(domains (t:=t) h []).Nodup from fun h => by simp [domains],ite_true]
  exact GaloisReservedGame.retained u hw ask q

end Foundations.GaloisReservedFlags
