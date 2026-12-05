import Definitions.Def_Foundations_ThresholdBLSLinear
import Definitions.Def_Foundations_BLSAggregateROM
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Construction 22.3. Multiple rows may belong to a single party. -/
namespace Foundations.ThresholdBLSSpan
open SigabaNeo Pairing ThresholdBLSLinear
variable (P : Certified.Params)
variable {I S R : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
variable [AddCommGroup R] [Module (F P) R]

def rows (owner : I → S) (J : Finset S) : Finset I := Finset.univ.filter fun i => owner i∈J

abbrev Matrix := I → ThresholdSpanSharing.Form (F P) R
def shares (M : Matrix P (I:=I) (R:=R)) (x : F P) (r : R) (i : I) := M i (x,r)

noncomputable def keys [Fintype R] (M : Matrix P (I:=I) (R:=R)) :=
  (Cslib.Probability.PMF.uniformOfFintype (F P)).bind fun x =>
    (Cslib.Probability.PMF.uniformOfFintype R).map fun r =>
      (P.val.g2 x.val,(fun i => P.val.g2 (shares P M x r i).val),shares P M x r)

def verify (pk : W) (h : F P) (s : W) := ∃ x : F P,pk=P.val.g2 x.val ∧ validShare P x h s

theorem verify_key (x h : F P) (s : W) : verify P (P.val.g2 x.val) h s ↔ s=sign P x h := by
  constructor
  · rintro ⟨y,hy,ok⟩
    have he := BLSKeyEncoding.unique P (a:=scalar P x) (b:=scalar P y) hy
    have eqn : x=y := ZMod.val_injective _ (congrArg Fin.val he)
    simpa [←eqn] using (valid_iff P y h s).mp ok
  · intro eqn;exact ⟨x,rfl,(valid_iff ..).mpr eqn⟩

open Classical in
noncomputable def bad (owner : I → S) (J : Finset S) (pk : I → W) (h : F P) (ss : I → W) :=
  J.filter fun j => ∃ i, owner i=j ∧ ¬verify P (pk i) h (ss i)

theorem blame_law (owner : I → S) (J : Finset S) (a : I → F P) (h : F P) (ss : I → W) (j : S) :
    j∈bad P owner J (fun i => P.val.g2 (a i).val) h ss ↔ j∈J ∧ ∃ i,owner i=j ∧ ss i≠sign P (a i) h := by
  classical
  simp [bad,verify_key]

open Classical in
noncomputable def combine (owner : I → S) (J : Finset S) (pk : I → W) (h : F P) (ss : I → W)
    (weights : rows owner J → F P) : Sum (Finset S) W :=
  let faults := bad P owner J pk h ss
  if faults.Nonempty then .inl faults else
    .inr (target P (Finset.univ : Finset (rows owner J)).toList weights (fun i => ss i))

theorem combine_law (owner : I → S) (J : Finset S) (a : I → F P) (x h : F P) (ss : I → W)
    (w : rows owner J → F P) (hw : ∑ j,w j*a j=x) :
    let faults := bad P owner J (fun i => P.val.g2 (a i).val) h ss
    combine P owner J (fun i => P.val.g2 (a i).val) h ss w =
      if faults.Nonempty then .inl faults else .inr (sign P x h) := by
  classical
  intro faults
  by_cases e : faults.Nonempty
  · simp [combine,faults,e] at *
  · have valid (j : rows owner J) : ss j=sign P (a j) h := by
      by_contra wrong
      exact e ⟨owner j, (blame_law P owner J a h ss _).2 ⟨(Finset.mem_filter.mp j.property).2,j,rfl,wrong⟩⟩
    have eqn : (fun j : rows owner J => ss j)=(fun j : rows owner J => sign P (a j) h) := funext valid
    unfold combine
    change (if faults.Nonempty then _ else _) = _
    rw [if_neg e,if_neg e,eqn]
    congr 1
    apply interpolate
    simpa using hw

theorem authorized [Fintype R] (owner : I → S) (M : Matrix P (I:=I) (R:=R)) (J : Finset S)
    (qualified : ThresholdSpanSharing.accepts M (rows owner J)) :
    ∃ w : rows owner J → F P, ∀ x r h ss,
      let a := shares P M x r
      let faults := bad P owner J (fun i => P.val.g2 (a i).val) h ss
      combine P owner J (fun i => P.val.g2 (a i).val) h ss w =
        if faults.Nonempty then .inl faults else .inr (sign P x h) := by
  obtain ⟨w,hw⟩ := ThresholdSpanSharing.reconstruct M _ qualified
  exact ⟨w,fun x r h ss => combine_law P owner J _ x h ss w (hw x r)⟩

end Foundations.ThresholdBLSSpan
