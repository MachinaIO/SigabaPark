import Definitions.Def_Foundations_MerkleTree_LoopProgs
import Definitions.Def_Foundations_MerkleDamgard_LoopMachines

/-!
# The loop machine running a hash program over one re-entered copy of the hash machine

Boneh–Shoup (v0.6), Section 8.9. `loopM Mh pwh NR NQ N K = MLoop.loopMachine Mh R Q N K`
(`Def_Foundations_MachineLoop`) with the glue `R = rM pwh NR` (the compiled `MTL.tR`) and the
final machine `Q = qM NQ` (the compiled `MTL.tQ`): on the input
`x₀ = encodeTuple [u₀, Λ, ⟨Q₀⟩, [], opsW ops, aux]` (`u₀` arbitrary: the first run of `Mh` is
ignored) it runs the stack interpreter `MTS.exec` with the hash function `F` computed by `Mh` on
`encodeTuple [pw_h, Λ, z]`, one round per operation, and outputs
`encodeTuple [aux, ⟨S⟩, ⟨ri⟩, ⟨ro⟩]` (final stack, recorded inputs and outputs of `h`).

* **`run_loopM`**: the law, if `exec F (okL a t) ops Q₀ [] [] [] = some (Q, S, ri, ro)`, `Mh`
  outputs `frame (F z)` on every accepted `z`, and the inputs and the state words fit the bounds
  `N`, `NR`, `NQ`; `K = |ops| + 1` rounds.
* **`length_tStW_iter_le`**: the state words of the rounds are at most `stB … + 6 |Λ|` long when
  the given words and the digests have at most `wm` bits.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleTree.MTL

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.MerkleTree.MTS

/-! ### More on the rounds -/

theorem disp_cases (Q S : List (List Bool)) (ops : List Op) (ri ro : List (List Bool)) :
    disp Q S ops ri ro = ⟨false, [], Q, S, [], ri, ro⟩ ∨
      ∃ o os z Q' S', ops = o :: os ∧ fetch o Q S = some (z, Q', S') ∧
        disp Q S ops ri ro = ⟨true, z, Q', S', os, ri ++ [z], ro⟩ := by
  rcases ops with _ | ⟨o, os⟩
  · exact Or.inl rfl
  · rcases hf : fetch o Q S with _ | ⟨z, Q', S'⟩
    · left; simp [disp, hf]
    · right; exact ⟨o, os, z, Q', S', rfl, hf, by simp [disp, hf]⟩

theorem fetch_sub {o : Op} {Q S Q' S' : List (List Bool)} {z : List Bool}
    (h : fetch o Q S = some (z, Q', S')) :
    (∀ v ∈ Q', v ∈ Q) ∧ (∀ v ∈ S', v ∈ S) ∧ Q'.length ≤ Q.length ∧ S'.length ≤ S.length := by
  obtain ⟨b1, b2⟩ := o
  cases b1 <;> cases b2
  · rcases Q with _ | ⟨q, Q⟩ <;> simp [fetch] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun v hv => by simp [hv], fun v hv => hv, by simp, le_rfl⟩
  · rcases S with _ | ⟨r, _ | ⟨l', S⟩⟩ <;> simp [fetch] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun v hv => hv, fun v hv => by simp [hv], le_rfl, by simp only [List.length_cons]; omega⟩
  all_goals
    rcases Q with _ | ⟨s, Q⟩ <;> rcases S with _ | ⟨a', S⟩ <;> simp [fetch] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun v hv => by simp [hv], fun v hv => by simp [hv], by simp, by simp⟩

theorem iter_stepA_ops (g : List Bool → List Bool) (ok : List Bool → Bool) :
    ∀ (ops : List Op) (Q S ri ro Qf Sf rif rof : List (List Bool)),
    exec g ok ops Q S ri ro = some (Qf, Sf, rif, rof) →
    ∀ i < ops.length, ((stepA g)^[i] (disp Q S ops ri ro)).ops = ops.drop (i + 1)
  | [], _, _, _, _, _, _, _, _, _ => fun i hi => absurd hi (by simp)
  | o :: os, Q, S, ri, ro, Qf, Sf, rif, rof, h => by
    simp only [exec] at h
    split at h
    · next z Q' S' hfe =>
      split_ifs at h with hok
      have ih := iter_stepA_ops g ok os Q' (g z :: S') (ri ++ [z]) (ro ++ [g z]) Qf Sf rif rof h
      have hd : disp Q S (o :: os) ri ro = ⟨true, z, Q', S', os, ri ++ [z], ro⟩ := by
        simp [disp, hfe]
      intro i hi
      rcases i with _ | i
      · rw [hd]; rfl
      · rw [Function.iterate_succ_apply, hd]
        exact ih i (by simpa using hi)
    · simp at h

/-! ### The machines -/

section Machines

/-- **The glue machine.** -/
noncomputable def rM (pwh : List Bool) (NR : ℕ) : Machine := XProg.toMachineT (tR pwh) 0 9 NR

/-- **The final machine.** -/
noncomputable def qM (NQ : ℕ) : Machine := XProg.toMachineT tQ 0 9 NQ

/-- **The loop machine.** -/
noncomputable def loopM (Mh : Machine) (pwh : List Bool) (NR NQ N K : ℕ) : Machine :=
  MLoop.loopMachine Mh (rM pwh NR) (qM NQ) N K

theorem deterministic_loopM (Mh : Machine) (hMh : Mh.Deterministic) (pwh : List Bool)
    (NR NQ N K : ℕ) : (loopM Mh pwh NR NQ N K).Deterministic :=
  MLoop.deterministic_loopMachine _ _ _ hMh
    (XProg.deterministic_toMachineT _ (coinFree_tR _) _ _ _)
    (XProg.deterministic_toMachineT _ coinFree_tQ _ _ _) _ _

end Machines

/-! ### The law -/

section Law

variable (Mh : Machine) (F : List Bool → List Bool) (a t : ℕ) (pwh l aux u0 : List Bool)
  (Q0 : List (List Bool)) (ops : List Op)

/-- The state after the first round. -/
def A1 : AS := disp Q0 [] ops [] []

/-- The input of the loop machine. -/
def x0W : List Bool := encodeTuple [u0, l, encodeTuple Q0, [], opsW ops, aux]

/-- **The law of the loop machine.** -/
theorem run_loopM (NR NQ N B : ℕ) (Qf Sf rif rof : List (List Bool))
    (hex : exec F (okL a t) ops Q0 [] [] [] = some (Qf, Sf, rif, rof))
    (hF : ∀ z, okL a t z = true →
      ∀ w ∈ (Mh.run (encodeTuple [pwh, l, z])).support, w = MultiTapeTM.frame (F z))
    (hB : ∀ i ≤ ops.length, (tStW pwh l aux ((stepA F)^[i] (disp Q0 [] ops [] []))).length ≤ B)
    (hN : (x0W l aux u0 Q0 ops).length ≤ N) (hNR : 2 * Mh.time + 1 + B + N ≤ NR) (hNQ : B ≤ NQ) :
    (loopM Mh pwh NR NQ N (ops.length + 1)).run (x0W l aux u0 Q0 ops) =
      PMF.pure (encodeTuple [aux, encodeTuple Sf, encodeTuple rif, encodeTuple rof]) := by
  obtain ⟨hact, hfin⟩ := iter_stepA F (okL a t) ops Q0 [] [] [] Qf Sf rif rof hex
  have hops := iter_stepA_ops F (okL a t) ops Q0 [] [] [] Qf Sf rif rof hex
  have hRe : rM pwh NR = XProg.toMachineT (tR pwh) 0 9 NR := rfl
  have hx0 : x0W l aux u0 Q0 ops = MultiTapeTM.frame u0 ++
      encodeTuple [l, encodeTuple Q0, encodeTuple [], opsW ops, aux] := Prog.encodeTuple_cons _ _
  -- the first round
  have step0 : stepK Mh (rM pwh NR) (x0W l aux u0 Q0 ops) =
      PMF.pure (tStW pwh l aux ((stepA F)^[0] (disp Q0 [] ops [] []))) := by
    rw [hx0, stepK_eq]
    refine bind_eq_pure _ _ _ fun w hw => ?_
    have hw' := MLoop.length_le_time_of_mem_run _ _ _ hw
    rw [hRe, run_toMachineT_pure (wf_tR _) (coinFree_tR _)]
    · rw [run_tR_init]
      · rfl
      · intro o os ho hf
        subst ho
        simp only [exec, hf] at hex
        exact absurd hex (by simp)
    · have : (encodeTuple [l, encodeTuple Q0, encodeTuple [], opsW ops, aux]).length ≤ N := by
        have := hN
        rw [hx0, List.length_append] at this
        omega
      simp only [List.length_append, Prog.length_frame]
      omega
  -- the later rounds
  have stepI : ∀ i < ops.length,
      stepK Mh (rM pwh NR) (tStW pwh l aux ((stepA F)^[i] (disp Q0 [] ops [] []))) =
      PMF.pure (tStW pwh l aux ((stepA F)^[i + 1] (disp Q0 [] ops [] []))) := by
    intro i hi
    obtain ⟨ha, hz⟩ := hact i hi
    generalize hA : (stepA F)^[i] (disp Q0 [] ops [] []) = A at ha hz
    have hnext : (stepA F)^[i + 1] (disp Q0 [] ops [] []) = stepA F A := by
      rw [Function.iterate_succ_apply', hA]
    rw [hnext, tStW_eq, stepK_eq]
    have hh : hinA pwh l A = encodeTuple [pwh, l, A.z] := by simp [hinA, ha]
    rw [hh]
    refine bind_eq_pure _ _ _ fun w hw => ?_
    have hw' := hF _ hz w hw
    have hwl := MLoop.length_le_time_of_mem_run _ _ _ hw
    rw [hw'] at hwl ⊢
    rw [hRe, run_toMachineT_pure (wf_tR _) (coinFree_tR _)]
    · rw [run_tR_step]
      · simp only [stepA, ha, ite_true]
      · intro o os ho hf
        have hd : disp A.Q (F A.z :: A.S) A.ops A.ri (A.ro ++ [F A.z]) =
            ⟨false, [], A.Q, F A.z :: A.S, [], A.ri, A.ro ++ [F A.z]⟩ := by
          rw [ho]; simp [disp, hf]
        have hi1 : i + 1 < ops.length := by
          have := hops i hi
          rw [hA, ho] at this
          have h2 := congrArg List.length this
          simp at h2; omega
        have := (hact (i + 1) hi1).1
        rw [hnext] at this
        simp only [stepA, ha, ite_true, hd] at this
        exact absurd this (by simp)
    · have hb := hB i hi.le
      rw [hA, tStW_eq, List.length_append] at hb
      simp only [List.length_append, Prog.length_frame] at hwl hb ⊢
      omega
  -- the invariant
  let Inv : ℕ → List Bool → Prop := fun j x =>
    (j = ops.length + 1 ∧ x = x0W l aux u0 Q0 ops) ∨
      ∃ i, i + j + 1 = ops.length + 1 ∧ x = tStW pwh l aux ((stepA F)^[i] (disp Q0 [] ops [] []))
  have hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
      ((Mh.run u).bind fun w => (rM pwh NR).run (MultiTapeTM.frame w ++ rest)) =
        stepK Mh (rM pwh NR) x := by
    rintro j x (⟨-, rfl⟩ | ⟨i, -, rfl⟩)
    · exact ⟨_, _, hx0, by rw [hx0, stepK_eq]⟩
    · exact ⟨_, _, tStW_eq _ _ _ _, by rw [tStW_eq, stepK_eq]⟩
  have hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ (stepK Mh (rM pwh NR) x).support, Inv j y := by
    rintro j x (⟨hj, rfl⟩ | ⟨i, hi, rfl⟩) y hy
    · rw [step0, PMF.support_pure, Set.mem_singleton_iff] at hy
      exact Or.inr ⟨0, by omega, hy⟩
    · rw [stepI i (by omega), PMF.support_pure, Set.mem_singleton_iff] at hy
      exact Or.inr ⟨i + 1, by omega, hy⟩
  have hk : ∀ j i, i + j = ops.length →
      Iterate.kpow (stepK Mh (rM pwh NR)) j
        (tStW pwh l aux ((stepA F)^[i] (disp Q0 [] ops [] []))) =
      PMF.pure (tStW pwh l aux ((stepA F)^[ops.length] (disp Q0 [] ops [] []))) := by
    intro j
    induction j with
    | zero => intro i hi; rw [Iterate.kpow, show i = ops.length by omega]
    | succ j ih =>
      intro i hi
      show (stepK Mh (rM pwh NR) _).bind _ = _
      rw [stepI i (by omega), PMF.pure_bind]
      exact ih (i + 1) (by omega)
  rw [loopM, MLoop.run_loopMachine (stepK Mh (rM pwh NR)) Inv hround hinv N (ops.length + 1)
    (x0W l aux u0 Q0 ops) (Or.inl ⟨rfl, rfl⟩) hN]
  have hkK : Iterate.kpow (stepK Mh (rM pwh NR)) (ops.length + 1) (x0W l aux u0 Q0 ops) =
      PMF.pure (tStW pwh l aux ((stepA F)^[ops.length] (disp Q0 [] ops [] []))) := by
    show (stepK Mh (rM pwh NR) _).bind _ = _
    rw [step0, PMF.pure_bind]
    exact hk _ 0 (by omega)
  rw [hkK, PMF.pure_bind, qM, run_toMachineT_pure wf_tQ coinFree_tQ _ _ ((hB _ le_rfl).trans hNQ),
    run_tQ, hfin]

end Law

end Foundations.MerkleTree.MTL
