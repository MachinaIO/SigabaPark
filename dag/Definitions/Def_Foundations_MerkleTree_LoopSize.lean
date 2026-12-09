import Definitions.Def_Foundations_MerkleTree_LoopMachine

/-!
# The size of the state words of the Merkle tree loop machine

Boneh–Shoup (v0.6), Section 8.9. The law `run_loopM` of the loop machine
(`Def_Foundations_MerkleTree_LoopMachine`) asks for a bound `B` on the state words
`tStW pwh Λ aux A` of all its rounds. This file discharges it.

**The invariant** (`Bnd wm nQ nS nri nro nops A`): every word of the queue, the stack, the
recorded inputs and outputs and the pending input `z` has at most `wm` bits, and the queue, the
stack, the records and the remaining operations have at most `nQ`, `nS`, `nri`, `nro`, `nops`
entries. **`iter_bnd`**: if the interpreter succeeds and every accepted input and its digest have
at most `wm` bits, then after `i ≤ |ops|` rounds from `disp Q S ops ri ro` the invariant holds with
`|Q|`, `|S| + i`, `|ri| + i + 1`, `|ro| + i`, `|ops|` (`disp_cases`-style induction following
`iter_stepA`, with `fetch_sub`).

**`length_tStW_le`**: under the invariant, `|tStW pwh Λ aux A| ≤ stB |pwh| |aux| wm nQ nS nri nro
nops + 6 |Λ|`. **`run_loopM_bnd`**: the law of the loop machine with `B` discharged, for an initial
stack and records that are empty and a queue of words of at most `wm` bits (`wm ≥ a, 2t`);
**`length_out_le`**: the output `encodeTuple [aux, ⟨S⟩, ⟨ri⟩, ⟨ro⟩]` then has at most
`outB |aux| wm |ops|` bits (independent of `Λ`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleTree.MTL

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.MerkleTree.MTS

/-! ### Lengths of tuples -/

theorem length_encodeTuple_le (w : ℕ) : ∀ xs : List (List Bool), (∀ v ∈ xs, v.length ≤ w) →
    (encodeTuple xs).length ≤ xs.length * (2 * w + 1)
  | [], _ => by simp [Prog.encodeTuple_nil]
  | x :: xs, h => by
    rw [Prog.encodeTuple_cons, List.length_append, Prog.length_frame, List.length_cons]
    have h1 := h x (by simp)
    have h2 := length_encodeTuple_le w xs (fun v hv => h v (by simp [hv]))
    nlinarith

theorem length_encodeTuple_le' (w n : ℕ) (xs : List (List Bool)) (h : ∀ v ∈ xs, v.length ≤ w)
    (hn : xs.length ≤ n) : (encodeTuple xs).length ≤ n * (2 * w + 1) :=
  (length_encodeTuple_le w xs h).trans (Nat.mul_le_mul_right _ hn)

theorem length_opsW (ops : List Op) : (opsW ops).length = 2 * ops.length := by
  induction ops with
  | nil => rfl
  | cons o os ih => rw [opsW_cons]; simp [ih]; ring

/-! ### The invariant -/

/-- **The size invariant** of a state of the loop. -/
def Bnd (wm nQ nS nri nro nops : ℕ) (A : AS) : Prop :=
  (∀ v ∈ A.Q, v.length ≤ wm) ∧ (∀ v ∈ A.S, v.length ≤ wm) ∧ (∀ v ∈ A.ri, v.length ≤ wm) ∧
    (∀ v ∈ A.ro, v.length ≤ wm) ∧ A.z.length ≤ wm ∧ A.Q.length ≤ nQ ∧ A.S.length ≤ nS ∧
    A.ri.length ≤ nri ∧ A.ro.length ≤ nro ∧ A.ops.length ≤ nops

theorem Bnd.mono {wm nQ nS nri nro nops nQ' nS' nri' nro' nops' : ℕ} {A : AS}
    (h : Bnd wm nQ nS nri nro nops A) (h1 : nQ ≤ nQ') (h2 : nS ≤ nS') (h3 : nri ≤ nri')
    (h4 : nro ≤ nro') (h5 : nops ≤ nops') : Bnd wm nQ' nS' nri' nro' nops' A := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  exact ⟨a1, a2, a3, a4, a5, by omega, by omega, by omega, by omega, by omega⟩

/-- **The invariant along the rounds.** -/
theorem iter_bnd (g : List Bool → List Bool) (ok : List Bool → Bool) (wm : ℕ)
    (hok : ∀ z, ok z = true → z.length ≤ wm) (hg : ∀ z, ok z = true → (g z).length ≤ wm) :
    ∀ (ops : List Op) (Q S ri ro Qf Sf rif rof : List (List Bool)),
    exec g ok ops Q S ri ro = some (Qf, Sf, rif, rof) →
    (∀ v ∈ Q, v.length ≤ wm) → (∀ v ∈ S, v.length ≤ wm) → (∀ v ∈ ri, v.length ≤ wm) →
    (∀ v ∈ ro, v.length ≤ wm) →
    ∀ i ≤ ops.length, Bnd wm Q.length (S.length + i) (ri.length + i + 1) (ro.length + i)
      ops.length ((stepA g)^[i] (disp Q S ops ri ro))
  | [], Q, S, ri, ro, _, _, _, _, _, hQ, hS, hri, hro => by
    intro i hi
    have : i = 0 := by simpa using hi
    subst this
    exact ⟨hQ, hS, hri, hro, by simp [disp], by simp [disp], by simp [disp], by simp [disp],
      by simp [disp], by simp [disp]⟩
  | o :: os, Q, S, ri, ro, Qf, Sf, rif, rof, h, hQ, hS, hri, hro => by
    simp only [exec] at h
    split at h
    · next z Q' S' hfe =>
      split_ifs at h with hz
      obtain ⟨sQ, sS, lQ, lS⟩ := fetch_sub hfe
      have hd : disp Q S (o :: os) ri ro = ⟨true, z, Q', S', os, ri ++ [z], ro⟩ := by
        simp [disp, hfe]
      have hs : stepA g (disp Q S (o :: os) ri ro) =
          disp Q' (g z :: S') os (ri ++ [z]) (ro ++ [g z]) := by
        rw [hd]; rfl
      intro i hi
      rcases i with _ | i
      · rw [Function.iterate_zero_apply, hd]
        refine ⟨fun v hv => hQ v (sQ v hv), fun v hv => hS v (sS v hv), fun v hv => ?_, hro,
          hok z hz, lQ, by simp only; omega, by simp, by simp, by simp⟩
        rcases List.mem_append.mp hv with hv | hv
        · exact hri v hv
        · rw [List.mem_singleton.mp hv]; exact hok z hz
      · rw [Function.iterate_succ_apply, hs]
        have ih := iter_bnd g ok wm hok hg os Q' (g z :: S') (ri ++ [z]) (ro ++ [g z]) Qf Sf rif
          rof h (fun v hv => hQ v (sQ v hv))
          (fun v hv => by
            rcases List.mem_cons.mp hv with hv | hv
            · rw [hv]; exact hg z hz
            · exact hS v (sS v hv))
          (fun v hv => by
            rcases List.mem_append.mp hv with hv | hv
            · exact hri v hv
            · rw [List.mem_singleton.mp hv]; exact hok z hz)
          (fun v hv => by
            rcases List.mem_append.mp hv with hv | hv
            · exact hro v hv
            · rw [List.mem_singleton.mp hv]; exact hg z hz)
          i (by simpa using hi)
        refine ih.mono lQ ?_ ?_ ?_ (by simp)
        · simp only [List.length_cons]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
    · simp at h

/-! ### The length of the state word -/

/-- The bound on the state words, without the `6 |Λ|` term. -/
def stB (P X wm nQ nS nri nro nops : ℕ) : ℕ :=
  2 * (2 * P + 2 * wm + 3) + 1 + 1 + (2 * (nQ * (2 * wm + 1)) + 1) +
    (2 * (nS * (2 * wm + 1)) + 1) + (2 * (2 * nops) + 1) + (2 * X + 1) +
    (2 * (nri * (2 * wm + 1)) + 1) + (2 * (nro * (2 * wm + 1)) + 1)

theorem length_hinA_le (pwh l : List Bool) (A : AS) (wm : ℕ) (hz : A.z.length ≤ wm) :
    (hinA pwh l A).length ≤ 2 * pwh.length + 2 * l.length + 2 * wm + 3 := by
  unfold hinA
  split_ifs
  · simp only [length_encodeTuple, List.map, List.sum_cons, List.sum_nil]; omega
  · simp

/-- **The length of the state word** under the invariant. -/
theorem length_tStW_le (pwh l aux : List Bool) (A : AS) {wm nQ nS nri nro nops : ℕ}
    (h : Bnd wm nQ nS nri nro nops A) :
    (tStW pwh l aux A).length ≤ stB pwh.length aux.length wm nQ nS nri nro nops + 6 * l.length := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  have e1 := length_hinA_le pwh l A wm a5
  have e2 := length_encodeTuple_le' wm nQ A.Q a1 a6
  have e3 := length_encodeTuple_le' wm nS A.S a2 a7
  have e4 := length_encodeTuple_le' wm nri A.ri a3 a8
  have e5 := length_encodeTuple_le' wm nro A.ro a4 a9
  have e6 := length_opsW A.ops
  unfold tStW stB
  simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
    List.length_nil]
  omega

/-- The bound on the output of the loop machine. -/
def outB (X wm n : ℕ) : ℕ :=
  (2 * X + 1) + (2 * (n * (2 * wm + 1)) + 1) + (2 * ((n + 1) * (2 * wm + 1)) + 1) +
    (2 * (n * (2 * wm + 1)) + 1)

/-! ### The law with the bound discharged -/

section Law

variable (Mh : Machine) (F : List Bool → List Bool) (a t wm : ℕ) (pwh l aux u0 : List Bool)
  (Q0 : List (List Bool)) (ops : List Op)

/-- The bound on the state words of a run from `Q₀` (empty stack and records). -/
def stB0 : ℕ := stB pwh.length aux.length wm Q0.length ops.length (ops.length + 1) ops.length
  ops.length + 6 * l.length

theorem bnd_run (Qf Sf rif rof : List (List Bool))
    (hex : exec F (okL a t) ops Q0 [] [] [] = some (Qf, Sf, rif, rof))
    (hwa : a ≤ wm) (hwt : 2 * t ≤ wm) (hFl : ∀ z, okL a t z = true → (F z).length ≤ wm)
    (hQ0 : ∀ v ∈ Q0, v.length ≤ wm) :
    ∀ i ≤ ops.length, Bnd wm Q0.length ops.length (ops.length + 1) ops.length ops.length
      ((stepA F)^[i] (disp Q0 [] ops [] [])) := by
  intro i hi
  have hok : ∀ z, okL a t z = true → z.length ≤ wm := by
    intro z hz
    simp only [okL, decide_eq_true_eq] at hz
    omega
  have := iter_bnd F (okL a t) wm hok hFl ops Q0 [] [] [] Qf Sf rif rof hex hQ0 (by simp)
    (by simp) (by simp) i hi
  refine this.mono le_rfl ?_ ?_ ?_ le_rfl <;> simp <;> omega

/-- **The law of the loop machine with the size bound discharged.** -/
theorem run_loopM_bnd (NR NQ N : ℕ) (Qf Sf rif rof : List (List Bool))
    (hex : exec F (okL a t) ops Q0 [] [] [] = some (Qf, Sf, rif, rof))
    (hF : ∀ z, okL a t z = true →
      ∀ w ∈ (Mh.run (encodeTuple [pwh, l, z])).support, w = MultiTapeTM.frame (F z))
    (hwa : a ≤ wm) (hwt : 2 * t ≤ wm) (hFl : ∀ z, okL a t z = true → (F z).length ≤ wm)
    (hQ0 : ∀ v ∈ Q0, v.length ≤ wm)
    (hN : (x0W l aux u0 Q0 ops).length ≤ N)
    (hNR : 2 * Mh.time + 1 + stB0 wm pwh l aux Q0 ops + N ≤ NR)
    (hNQ : stB0 wm pwh l aux Q0 ops ≤ NQ) :
    (loopM Mh pwh NR NQ N (ops.length + 1)).run (x0W l aux u0 Q0 ops) =
      PMF.pure (encodeTuple [aux, encodeTuple Sf, encodeTuple rif, encodeTuple rof]) :=
  run_loopM Mh F a t pwh l aux u0 Q0 ops NR NQ N (stB0 wm pwh l aux Q0 ops) Qf Sf rif rof hex hF
    (fun i hi => length_tStW_le pwh l aux _ (bnd_run F a t wm Q0 ops Qf Sf rif rof hex hwa hwt
      hFl hQ0 i hi)) hN hNR hNQ

/-- **The output of the loop machine is short**: at most `outB |aux| wm |ops|` bits. -/
theorem length_out_le (Qf Sf rif rof : List (List Bool))
    (hex : exec F (okL a t) ops Q0 [] [] [] = some (Qf, Sf, rif, rof))
    (hwa : a ≤ wm) (hwt : 2 * t ≤ wm) (hFl : ∀ z, okL a t z = true → (F z).length ≤ wm)
    (hQ0 : ∀ v ∈ Q0, v.length ≤ wm) :
    (encodeTuple [aux, encodeTuple Sf, encodeTuple rif, encodeTuple rof]).length ≤
      outB aux.length wm ops.length := by
  have hb := bnd_run F a t wm Q0 ops Qf Sf rif rof hex hwa hwt hFl hQ0 _ le_rfl
  rw [(iter_stepA F (okL a t) ops Q0 [] [] [] Qf Sf rif rof hex).2] at hb
  obtain ⟨-, a2, a3, a4, -, -, a7, a8, a9, -⟩ := hb
  dsimp only at a2 a3 a4 a7 a8 a9
  have e3 := length_encodeTuple_le' wm _ Sf a2 a7
  have e4 := length_encodeTuple_le' wm _ rif a3 a8
  have e5 := length_encodeTuple_le' wm _ rof a4 a9
  unfold outB
  simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
    List.length_nil]
  omega

end Law

end Foundations.MerkleTree.MTL
