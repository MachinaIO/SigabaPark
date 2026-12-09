import Definitions.Def_Foundations_Cascade_Prep
import Definitions.Def_Foundations_Impl_NMAC

/-! # The variable-length cascade as a single re-entrant machine

A dummy first iteration loads the keyed first call. Exhausted inputs stay idle
for the remaining rounds. A block may itself be empty. -/

namespace Foundations.Cascade.Tape

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL

/-- A finite execution described by its framed call and continuation at each round. -/
def Trace (M R : Machine) : ℕ → List Bool → List Bool → Prop
  | 0, x, z => x = z
  | j+1, x, z => ∃ u r y, x = MultiTapeTM.frame u ++ r ∧
      ((M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ r)) = PMF.pure y ∧ Trace M R j y z

theorem run_trace (M R Q : Machine) (B j : ℕ) (x z : List Bool)
    (h : Trace M R j x z) (hx : x.length ≤ B) :
    (MLoop.loopMachine M R Q B j).run x = Q.run z := by
  let f := stepK M R
  have hr : ∀ k y, Trace M R (k+1) y z → ∃ u r, y = MultiTapeTM.frame u ++ r ∧
      ((M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ r)) = f y := by
    rintro _ _ ⟨u,r,v,rfl,-,-⟩
    exact ⟨u,r,rfl,(stepK_eq ..).symm⟩
  have hi : ∀ k y, Trace M R (k+1) y z → ∀ v ∈ (f y).support, Trace M R k v z := by
    rintro _ _ ⟨u,r,v,rfl,he,ht⟩ a ha
    rw [show f _ = _ from stepK_eq M R u r, he, PMF.mem_support_pure_iff] at ha
    exact ha ▸ ht
  have hk : ∀ k y, Trace M R k y z → Iterate.kpow f k y = PMF.pure z := by
    intro k
    induction k with
    | zero => intro y hy; exact congrArg PMF.pure hy
    | succ k ih =>
      rintro _ ⟨u,r,v,rfl,he,ht⟩
      show (f _).bind _ = _
      rw [show f _ = _ from stepK_eq M R u r, he, PMF.pure_bind, ih _ ht]
  rw [MLoop.run_loopMachine f (fun k y => Trace M R k y z) hr hi B j x h hx,
    hk _ _ h, PMF.pure_bind]

def bound (pw tag : List Bool) (κ n ell : ℕ) : ℕ :=
  2*(2*(pw.length+κ+n)+3) + 2*pw.length + 2*(ell*(2*n+1)) + 2*κ + 2*tag.length + 10

noncomputable def roundM (B : ℕ) (M : Machine) : Machine :=
  XProg.toMachineT roundP 0 9 (B + 2*M.time+1)

noncomputable def finalM (B : ℕ) : Machine := XProg.toMachineT qProg 0 9 B

noncomputable def machine (pw : List Bool) (B ell : ℕ) (M : Machine) : Machine :=
  (loadM pw B).andThenLin (MLoop.loopMachine M (roundM B M) (finalM B) B (ell+1))

theorem det_machine (pw : List Bool) (B ell : ℕ) (M : Machine) (hd : M.Deterministic) :
    (machine pw B ell M).Deterministic :=
  Carry.deterministic_andThenLin _ _ (det_loadM pw B) (MLoop.deterministic_loopMachine _ _ _ hd
    (XProg.deterministic_toMachineT _ cf_roundP _ _ _) (XProg.deterministic_toMachineT _ coinFree_qProg _ _ _) _ _)

section Law

variable (pw tag : List Bool) (κ n ell : ℕ) (M : Machine) (F : List Bool → List Bool → List Bool)


private theorem msg_bound (xs : List (List Bool)) (he : xs.length ≤ ell) (hl : ∀ a ∈ xs, a.length = n) :
    (encodeTuple xs).length ≤ ell*(2*n+1) := by
  rw [Glue.length_encodeTuple_eq xs n hl]
  exact Nat.mul_le_mul_right _ he

private theorem st_bound (u msg a t : List Bool) (hu : u.length ≤ 2*(pw.length+κ+n)+3)
    (hm : msg.length ≤ ell*(2*n+1)) (ha : a.length ≤ 1) (ht : t.length = κ) :
    (stW u pw msg a t).length ≤ (bound pw tag κ n ell) := by
  simp only [stW, length_encodeTuple, List.map, List.sum_cons, List.sum_nil, bound]
  omega

private theorem idle (w t : List Bool) (xs : List (List Bool)) (hw : w.length ≤ M.time)
    (he : xs.length ≤ ell) (hl : ∀ a ∈ xs, a.length = n) (ht : t.length = κ) :
    (roundM (bound pw tag κ n ell) M).run (MultiTapeTM.frame w ++ stR pw (encodeTuple xs) [false] t) =
      PMF.pure (next pw t xs) := by
  rw [roundM, run_toMachineT_pure wf_roundP cf_roundP, run_roundP_idle]
  have h := st_bound pw tag κ n ell [] _ [false] t (by simp) (msg_bound n ell xs he hl) (by decide) ht
  rw [stW_eq, List.length_append] at h
  rw [List.length_append, Prog.length_frame]
  omega

variable (hlen : ∀ t a, t.length = κ → a.length = n → (F t a).length = κ)
  (hraw : ∀ t a, t.length = κ → a.length = n → ∀ w ∈ (M.run (encodeTuple [pw,t,a])).support,
    w = MultiTapeTM.frame (F t a))

include hlen hraw in
private theorem block_trace : ∀ (j : ℕ) (t : List Bool) (xs : List (List Bool)), t.length = κ →
    xs.length ≤ ell → xs.length ≤ j → (∀ a ∈ xs, a.length = n) →
    Trace M (roundM (bound pw tag κ n ell) M) j (next pw t xs) (next pw (NMAC.cascade F t xs) []) := by
  intro j
  induction j with
  | zero =>
    intro t xs _ _ hj _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hj)
    rfl
  | succ j ih =>
    intro t xs ht he hj hl
    cases xs with
    | nil =>
      refine ⟨[], _, next pw t [], stW_eq .., bind_eq_pure _ _ _ ?_, ih t [] ht (by simp) (by simp) (by simp)⟩
      intro w hw
      exact idle pw tag κ n ell M w t [] (MLoop.length_le_time_of_mem_run _ _ _ hw) (by simp) (by simp) ht
    | cons a xs =>
      have ha := hl a (by simp)
      have htl : ∀ b ∈ xs, b.length = n := fun b hb => hl b (by simp [hb])
      have he' : xs.length ≤ ell := by simp only [List.length_cons] at he; omega
      refine ⟨_, _, next pw (F t a) xs, stW_eq .., bind_eq_pure _ _ _ ?_,
        ih _ _ (hlen _ _ ht ha) he' (by simpa using hj) htl⟩
      intro w hw
      have hwlen := MLoop.length_le_time_of_mem_run _ _ _ hw
      obtain rfl := hraw _ _ ht ha w hw
      rw [roundM, run_toMachineT_pure wf_roundP cf_roundP, run_roundP_act]
      have h := st_bound pw tag κ n ell (encodeTuple [pw,t,a]) _ [true] t
        (by rw [PRFMAC.length_three, ht, ha]; omega) (msg_bound n ell xs he' htl) (by decide) ht
      rw [stW_eq, List.length_append] at h
      rw [List.length_append, Prog.length_frame]
      omega

include hlen hraw in
theorem run_machine (t : List Bool) (xs : List (List Bool)) (ht : t.length = κ)
    (he : xs.length ≤ ell) (hl : ∀ a ∈ xs, a.length = n) :
    (machine pw (bound pw tag κ n ell) ell M).run (encodeTuple [tag,t,encodeTuple xs]) =
      PMF.pure (MultiTapeTM.frame (NMAC.cascade F t xs)) := by
  have hm := msg_bound n ell xs he hl
  have hin : (encodeTuple [tag,t,encodeTuple xs]).length ≤ (bound pw tag κ n ell) := by
    rw [PRFMAC.length_three, bound]; omega
  have hx := st_bound pw tag κ n ell [] _ [false] t (by simp) hm (by decide) ht
  have htr : Trace M (roundM (bound pw tag κ n ell) M) (ell+1) (stW [] pw (encodeTuple xs) [false] t)
      (next pw (NMAC.cascade F t xs) []) :=
    ⟨[], _, _, stW_eq .., bind_eq_pure _ _ _ (fun w hw =>
      idle pw tag κ n ell M w t xs (MLoop.length_le_time_of_mem_run _ _ _ hw) he hl ht),
      block_trace pw tag κ n ell M F hlen hraw ell t xs ht he he hl⟩
  rw [machine, Machine.run_andThenLin, run_loadM _ _ _ _ _ hin, PMF.pure_bind,
    run_trace _ _ _ _ _ _ _ htr hx, next, finalM, run_toMachineT_pure wf_qProg coinFree_qProg, run_qProg]
  exact st_bound pw tag κ n ell [] [] [false] _ (by simp) (by simp) (by decide)
    (NMAC.length_cascade F κ n hlen xs t ht hl)

end Law
end Foundations.Cascade.Tape
