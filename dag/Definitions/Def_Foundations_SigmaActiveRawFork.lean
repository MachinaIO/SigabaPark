import Definitions.Def_Foundations_SigmaActiveRawPass
/-! # Forking the five-channel source with the native special extractor
The two fresh challenge tapes share the private probing history and all
remaining source coins. The actual extractor receives the two raw responses. -/
namespace Foundations.SigmaActiveRawFork
open SigabaNeo Cslib Probability SchnorrID SigmaProtocol SigmaNativeFinalResume SigmaActiveVerdict
open SigmaActiveRawPass (read)
abbrev W := List Bool
abbrev Seed (Y : Type) (A : Machine 5) := Y × Option (Saved A)
noncomputable def once {Y : Type} {h : ℕ} (A : Machine 5) (check : Y → Check h) (D : PMF (Seed Y A)) :=
  D.bind fun u => (PMF.uniformOfFintype (Chal h)).map fun c => (read A (check u.1) u.2 c).ok
noncomputable def fork (R : Relation) (p : Params) (J : Impl sig) (A : Machine 5)
    (check : R.Y → Check p.chalLen) (u : Seed R.Y A) :=
  let U := PMF.uniformOfFintype (Chal p.chalLen)
  U.bind fun c => U.bind fun d =>
    let left := read A (check u.1) u.2 c
    let right := read A (check u.1) u.2 d
    extract (R:=R) p J u.1 left.t (List.ofFn c) left.z (List.ofFn d) right.z
noncomputable def results (R : Relation) (p : Params) (J : Impl sig) (A : Machine 5)
    (check : R.Y → Check p.chalLen) (D : PMF (Seed R.Y A)) :=
  D.bind fun u => (fork R p J A check u).map (u.1,·)

open Classical in
theorem sound (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (A : Machine 5) (check : R.Y → Check p.chalLen) (D : PMF (Seed R.Y A))
    (valid : ∀ y t c z,check y t c z=true → Accepting p J y t (List.ofFn c) z) :
    let ε := (once A check D true).toReal
    ε^2-ε/2^p.chalLen ≤ ((results R p J A check D).map (fun k => decide (R.IsWitWord k.2 k.1)) true).toReal := by
  intro ε
  let U := PMF.uniformOfFintype (Chal p.chalLen)
  let ok := fun (u : Seed R.Y A) (c : Chal p.chalLen) (_ : Unit) => (read A (check u.1) u.2 c).ok
  let ans := fun (_ : Seed R.Y A) (_ : Chal p.chalLen) => PMF.pure ()
  have lower := Rewinding.sq_sub_le_twice D ans ok
  have one : Rewinding.once D (fun _ => U) ans ok=once A check D := by
    simp only [Rewinding.once,once,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
      ans,ok,U,PMF.pure_bind,PMF.bind_pure_comp]
    apply congrArg (PMF.bind _);funext u;exact PMF.bind_pure_comp ..
  change _^2 - _ / _ ≤ _ at lower
  rw [show (Fintype.card (Chal p.chalLen):ℝ)=2^p.chalLen by simp [Chal],one] at lower
  apply lower.trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  simp only [Rewinding.twice,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
    ans,PMF.pure_bind,results,fork,PMF.map_bind,PMF.map_comp,Function.comp_def]
  apply SigmaMachineRewind.mono_bind
  intro u _
  apply SigmaMachineRewind.mono_bind
  intro c _
  apply SigmaMachineRewind.mono_bind
  intro d _
  by_cases hit : ok u c ()=true ∧ ok u d ()=true ∧ c≠d
  · obtain ⟨l,r,ne⟩ := hit
    let b := read A (check u.1) u.2 c
    let e := read A (check u.1) u.2 d
    have left := SigmaActiveRawPass.verified R p J u.1 A _ (valid u.1) u.2 c l
    have right := SigmaActiveRawPass.verified R p J u.1 A _ (valid u.1) u.2 d r
    rw [←SigmaActiveRawPass.common A (check u.1) u.2 c d] at right
    have result := ss u.1 b.t (List.ofFn c) b.z (List.ofFn d) e.z (by simp [IsChal]) (by simp [IsChal])
      (fun eq => ne (List.ofFn_injective eq)) left right
    have all := SchnorrID.map_eq_pure_of_const _ (fun w => decide (R.IsWitWord w u.1)) true
      (fun w hw => decide_eq_true (result w hw))
    rw [all,PMF.pure_apply_self];exact PMF.coe_le_one _ _
  · have no : (ok u c () && ok u d () && c != d)=false := by simpa using hit
    simp [no]
end Foundations.SigmaActiveRawFork
