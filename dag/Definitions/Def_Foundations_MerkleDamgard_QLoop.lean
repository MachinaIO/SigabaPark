import Definitions.Def_Foundations_MerkleDamgard_QProgs

/-!
# The two chains of Theorem 8.3 with one re-entered copy of the compression machine

Boneh–Shoup (v0.6), proof of Theorem 8.3 (p. 297): the wrapper `B` recomputes the chains of
`H_MD(M)` and `H_MD(M')` and scans their compression inputs backwards. Here the two chains run in
**one loop machine** `MLoop.loopMachine Mh R Q N K` (`Def_Foundations_MachineLoop`) over the
compression machine `Mh`, with the glue `R = cgM` (the compiled `cgProg` of
`Def_Foundations_MerkleDamgard_QProgs`) and the final machine `Q = scM` (the compiled backward
scan `scProg`), `K = 2 · numBlocks L + 1` rounds (one set-up round, then at most `numBlocks L`
blocks per message).

* The abstract rounds: `gS2 F σ` (switch, then one compression call on `t ‖ block`, recording the
  input), the invariant `Good2` (`good_gS2`), and the run of a whole chain (`iter_chain`): after
  the blocks `bs` of the current message the chaining value is `chain F t bs` and the record is
  `(inputs F t bs).reverse.flatten`.
* **`run_hashQ`**: on `encodeTuple [Λ, Λ, P, P']` (`P`, `P'` multiples of `ℓ` bits, at most
  `numBlocks L · ℓ` bits) the loop machine outputs the scan of the final state.
* **`run_hashQ_pad`**: for `P = pad M`, `P' = pad M'` the output is the backward scan `extract`
  (`encodeTuple [x, y]` or `[]`), and **`run_hashQ_nil`**: for `P = P' = []` it is `[]`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleDamgard.MDQ

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL

/-! ### The abstract rounds -/

section Model

variable (q : Params) (F : List Bool → List Bool)

/-- **One round**: switch if needed, then (if a block is left) one compression call on
`x = t ‖ block`, prepending `x` to the record. -/
def gS2 (σ : QS) : QS :=
  if (sw q σ).P = [] then sw q σ
  else ⟨(sw q σ).P.drop q.blockLen, (sw q σ).P', F (xIn q (sw q σ)), xIn q (sw q σ) ++ (sw q σ).c,
    (sw q σ).r⟩

/-- The bound on the words of the state. -/
def recMax : ℕ := 2 * (q.chainLen + q.blockLen) * padMax q

/-- **The invariant**: whole blocks, `n`-bit chaining value, and the potential
`ℓ (|c| + |r|) + (n + ℓ)(|P| + |P'|)` at most `2 (n + ℓ) · padMax`. -/
def Good2 (σ : QS) : Prop :=
  q.blockLen ∣ σ.P.length ∧ q.blockLen ∣ σ.P'.length ∧ σ.t.length = q.chainLen ∧
    q.blockLen * (σ.c.length + σ.r.length) +
      (q.chainLen + q.blockLen) * (σ.P.length + σ.P'.length) ≤ recMax q

theorem good_sw (hq : q.Valid) (σ : QS) (hs : Good2 q σ) : Good2 q (sw q σ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold sw
  split_ifs with h
  · refine ⟨h2, by simp, hq.2.2.1, ?_⟩
    simp only [List.length_nil, h.1, Nat.zero_add, Nat.add_zero] at h4 ⊢
    have : q.blockLen * σ.c.length ≤ q.blockLen * (σ.c.length + σ.r.length) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · exact ⟨h1, h2, h3, h4⟩

theorem good_len (σ : QS) (hs : Good2 q σ) (hℓ : 0 < q.blockLen) :
    σ.P.length ≤ recMax q ∧ σ.P'.length ≤ recMax q ∧ σ.c.length ≤ recMax q ∧
      σ.r.length ≤ recMax q := by
  obtain ⟨-, -, -, h4⟩ := hs
  have a1 : σ.c.length + σ.r.length ≤ q.blockLen * (σ.c.length + σ.r.length) :=
    Nat.le_mul_of_pos_left _ hℓ
  have a2 : σ.P.length + σ.P'.length ≤ (q.chainLen + q.blockLen) * (σ.P.length + σ.P'.length) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The compression input of an active round has `n + ℓ` bits. -/
theorem length_xIn (σ : QS) (hs : Good2 q σ) (hP : σ.P ≠ []) (hℓ : 0 < q.blockLen) :
    (xIn q σ).length = q.chainLen + q.blockLen ∧ q.blockLen ≤ σ.P.length := by
  obtain ⟨⟨c, hc⟩, -, h3, -⟩ := hs
  have hc1 : q.blockLen ≤ σ.P.length := by
    rcases c with _ | c
    · simp at hc; exact absurd hc hP
    · rw [hc, Nat.mul_succ]; omega
  refine ⟨?_, hc1⟩
  simp only [xIn, List.length_append, List.length_take]; omega

variable (hFl : ∀ x : List Bool, x.length = q.chainLen + q.blockLen → (F x).length = q.chainLen)

include hFl in
theorem good_gS2 (hq : q.Valid) (σ : QS) (hs : Good2 q σ) : Good2 q (gS2 q F σ) := by
  have hs' := good_sw q hq σ hs
  unfold gS2
  split_ifs with h0
  · exact hs'
  · obtain ⟨hx, hc1⟩ := length_xIn q _ hs' h0 hq.1
    obtain ⟨⟨c, hc⟩, h2, h3, h4⟩ := hs'
    refine ⟨⟨c - 1, ?_⟩, h2, hFl _ hx, ?_⟩
    · simp only [List.length_drop, hc, Nat.mul_sub_one]
    · simp only [List.length_drop, List.length_append, hx]
      obtain ⟨p0, hp0⟩ : ∃ p0, (sw q σ).P.length = q.blockLen + p0 := ⟨_, (Nat.add_sub_cancel' hc1).symm⟩
      rw [hp0, show q.blockLen + p0 - q.blockLen = p0 by omega]
      rw [hp0] at h4
      have e : q.blockLen * (q.chainLen + q.blockLen + (sw q σ).c.length + (sw q σ).r.length) +
          (q.chainLen + q.blockLen) * (p0 + (sw q σ).P'.length) =
          q.blockLen * ((sw q σ).c.length + (sw q σ).r.length) +
          (q.chainLen + q.blockLen) * (q.blockLen + p0 + (sw q σ).P'.length) := by ring
      omega

/-- **A whole chain**: after the blocks `bs` of the current message (no switch on the way). -/
theorem iter_chain (hℓ : 0 < q.blockLen) : ∀ (bs : List (List Bool)) (P' t c r : List Bool),
    (∀ b ∈ bs, b.length = q.blockLen) →
    (gS2 q F)^[bs.length] ⟨bs.flatten, P', t, c, r⟩ =
      ⟨[], P', chain F t bs, (inputs F t bs).reverse.flatten ++ c, r⟩
  | [], P', t, c, r, _ => by simp [chain, inputs]
  | b :: bs, P', t, c, r, hb => by
    have hbl : b.length = q.blockLen := hb b (by simp)
    have hb0 : b ≠ [] := by intro h; rw [h] at hbl; simp at hbl; omega
    have hsw : sw q ⟨b ++ bs.flatten, P', t, c, r⟩ = ⟨b ++ bs.flatten, P', t, c, r⟩ := by
      simp [sw, hb0]
    have hstep : gS2 q F ⟨(b :: bs).flatten, P', t, c, r⟩ =
        ⟨bs.flatten, P', F (t ++ b), (t ++ b) ++ c, r⟩ := by
      simp only [List.flatten_cons, gS2, hsw]
      rw [if_neg (by simp [hb0])]
      simp [xIn, List.drop_append_of_le_length, hbl, List.take_append_of_le_length]
    rw [List.length_cons, Function.iterate_succ_apply, hstep,
      iter_chain hℓ bs P' _ _ r (fun b' hb' => hb b' (by simp [hb']))]
    simp [chain, inputs]

/-- The rest state is a fixed point. -/
theorem gS2_fix (t c r : List Bool) : gS2 q F ⟨[], [], t, c, r⟩ = ⟨[], [], t, c, r⟩ := by
  simp [gS2, sw]

theorem iter_fix (t c r : List Bool) : ∀ j, (gS2 q F)^[j] ⟨[], [], t, c, r⟩ = ⟨[], [], t, c, r⟩
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply, gS2_fix, iter_fix t c r j]

/-- The switch round equals a round from the start of the second chain. -/
theorem gS2_switch (P' t c r : List Bool) (hP' : P' ≠ []) :
    gS2 q F ⟨[], P', t, c, r⟩ = gS2 q F ⟨P', [], q.iv, [], c⟩ := by
  have e1 : sw q ⟨[], P', t, c, r⟩ = ⟨P', [], q.iv, [], c⟩ := by simp [sw, hP']
  have e2 : sw q ⟨P', [], q.iv, [], c⟩ = ⟨P', [], q.iv, [], c⟩ := by simp [sw, hP']
  simp only [gS2, e1, e2]

/-- **The two chains**: from `(pad M, pad M', IV)`, after at least `u + v` rounds, the records are
the reversed inputs of the two chains. -/
theorem iter_two (hq : q.Valid) (M M' : List Bool) (j : ℕ)
    (hj : numBlocks q M.length + numBlocks q M'.length ≤ j) :
    (gS2 q F)^[j] ⟨pad q M, pad q M', q.iv, [], []⟩ =
      ⟨[], [], mdHash q F M',
        (inputs F q.iv (blocks q (pad q M'))).reverse.flatten,
        (inputs F q.iv (blocks q (pad q M))).reverse.flatten⟩ := by
  have hℓ := hq.1
  obtain ⟨f1, -, l1⟩ := blocks_pad q hℓ M
  obtain ⟨f2, b2, l2⟩ := blocks_pad q hℓ M'
  have hb1 := (blocks_pad q hℓ M).2.1
  set u := numBlocks q M.length
  set v := numBlocks q M'.length
  have hv : 1 ≤ v := by
    have := numBlocks_spec q hℓ M'.length
    rcases Nat.eq_zero_or_pos v with h | h
    · simp only [v] at h; rw [h] at this; simp at this
    · exact h
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + v + u := ⟨j - v - u, by omega⟩
  have hP' : pad q M' ≠ [] := by simp [pad, padBlock]
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  have h1 := iter_chain q F hℓ (blocks q (pad q M)) (pad q M') q.iv [] [] hb1
  rw [l1, f1, List.append_nil] at h1
  rw [h1]
  obtain ⟨v0, hv0⟩ : ∃ v0, v = v0 + 1 := ⟨v - 1, by omega⟩
  rw [hv0, Function.iterate_succ_apply, gS2_switch q F _ _ _ _ hP', ← Function.iterate_succ_apply,
    show v0.succ = v by omega]
  have h2 := iter_chain q F hℓ (blocks q (pad q M')) [] q.iv [] (inputs F q.iv (blocks q (pad q M))).reverse.flatten b2
  rw [l2, f2, List.append_nil] at h2
  rw [h2, iter_fix]
  rfl

end Model

/-! ### The machines -/

section Machines

variable (q : Params) (k : ℕ)

/-- The bound on the hash inputs `encodeTuple [pw_h, Λ, x]`. -/
def uMax (T : ℕ) : ℕ := 2 * ((hPw q k).length + T + q.chainLen + q.blockLen) + 3

/-- The bound on the state words. -/
def st8B (T : ℕ) : ℕ :=
  2 * uMax q k T + 1 + (2 * T + 1) + 4 * (2 * recMax q + 1) + 3 + (2 * q.chainLen + 1)

/-- The bound on the inputs of the glue, for hash outputs of at most `H` bits. -/
def cgB (T H : ℕ) : ℕ := 2 * H + 1 + st8B q k T

/-- The bound on the initial word `encodeTuple [Λ, Λ, P, P']`. -/
def x0B (T : ℕ) : ℕ := 4 * T + 4 * recMax q + 4

/-- The number of rounds. -/
def nQ : ℕ := 2 * numBlocks q q.maxLen + 1

/-- The block size of the scan. -/
def mB : ℕ := q.chainLen + q.blockLen

/-- The number of blocks compared by the scan, plus one. -/
def fB : ℕ := numBlocks q q.maxLen + 1

/-- **The glue machine.** -/
noncomputable def cgM (T H : ℕ) : Machine :=
  XProg.toMachineT (cgProg q (hPw q k)) 0 9 (cgB q k T H)

/-- **The final scan machine.** -/
noncomputable def scM (T : ℕ) : Machine := XProg.toMachineT (scProg (mB q) (fB q)) 0 9 (st8B q k T)

/-- **The loop machine of the two chains** over the compression machine `Mh`. -/
noncomputable def hashQ (Mh : Machine) (T : ℕ) : Machine :=
  MLoop.loopMachine Mh (cgM q k T Mh.time) (scM q k T) (x0B q T) (nQ q)

theorem deterministic_hashQ (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (hashQ q k Mh T).Deterministic :=
  MLoop.deterministic_loopMachine _ _ _ hMh
    (XProg.deterministic_toMachineT _ (coinFree_cgProg _ _) _ _ _)
    (XProg.deterministic_toMachineT _ (coinFree_scProg _ _) _ _ _) _ _

theorem length_st8_le (T : ℕ) (u l p p' a t c r : List Bool)
    (hu : u.length ≤ uMax q k T) (hl : l.length ≤ T) (hp : p.length ≤ recMax q)
    (hp' : p'.length ≤ recMax q) (ha : a.length ≤ 1) (ht : t.length = q.chainLen)
    (hc : c.length ≤ recMax q) (hr : r.length ≤ recMax q) :
    (stW8 u l p p' a t c r).length ≤ st8B q k T := by
  simp only [stW8, length_encodeTuple, List.map, List.sum_cons, List.sum_nil, st8B]
  omega

theorem stW8_eq (u l p p' a t c r : List Bool) :
    stW8 u l p p' a t c r = MultiTapeTM.frame u ++ encodeTuple [l, p, p', a, t, c, r] := rfl

theorem run_cgM_init (T H : ℕ) (w l P P' : List Bool) (hw : w.length ≤ H) (hl : l.length ≤ T)
    (hP : P.length ≤ recMax q) (hP' : P'.length ≤ recMax q) :
    (cgM q k T H).run (MultiTapeTM.frame w ++ encodeTuple [l, P, P']) =
      PMF.pure (advW2 q (hPw q k) l ⟨P, P', q.iv, [], []⟩) := by
  rw [cgM, run_toMachineT_pure (wf_cgProg _ _) (coinFree_cgProg _ _), run_cg_init]
  simp only [List.length_append, Prog.length_frame, length_encodeTuple, List.map, List.sum_cons,
    List.sum_nil, cgB, st8B]
  omega

theorem run_cgM_act (T H : ℕ) (t' l P P' t c r : List Bool) (hw : 2 * t'.length + 1 ≤ H)
    (hl : (encodeTuple [l, P, P', [true], t, c, r]).length ≤ st8B q k T) :
    (cgM q k T H).run (MultiTapeTM.frame (MultiTapeTM.frame t') ++
        encodeTuple [l, P, P', [true], t, c, r]) =
      PMF.pure (advW2 q (hPw q k) l ⟨P, P', t', c, r⟩) := by
  rw [cgM, run_toMachineT_pure (wf_cgProg _ _) (coinFree_cgProg _ _), run_cg_act]
  simp only [List.length_append, Prog.length_frame, cgB]
  omega

theorem run_cgM_idle (T H : ℕ) (w l P P' t c r : List Bool) (hw : w.length ≤ H)
    (hl : (encodeTuple [l, P, P', [false], t, c, r]).length ≤ st8B q k T) :
    (cgM q k T H).run (MultiTapeTM.frame w ++ encodeTuple [l, P, P', [false], t, c, r]) =
      PMF.pure (advW2 q (hPw q k) l ⟨P, P', t, c, r⟩) := by
  rw [cgM, run_toMachineT_pure (wf_cgProg _ _) (coinFree_cgProg _ _), run_cg_idle]
  simp only [List.length_append, Prog.length_frame, cgB]
  omega

theorem run_scM (T : ℕ) (u l p p' a t c r : List Bool)
    (h : (stW8 u l p p' a t c r).length ≤ st8B q k T) :
    (scM q k T).run (stW8 u l p p' a t c r) = PMF.pure (scanF (mB q) (fB q) r c) := by
  rw [scM, run_toMachineT_pure (wf_scProg _ _) (coinFree_scProg _ _) _ _ h, run_scProg]

end Machines

/-! ### The rounds of the loop machine -/

section Rounds

variable (q : Params) (k : ℕ) (Mh : Machine) (F : List Bool → List Bool) (l : List Bool) (T : ℕ)
  (hq : q.Valid)
  (hF : ∀ x : List Bool, x.length = q.chainLen + q.blockLen →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, x])).support, w = MultiTapeTM.frame (F x))
  (hFl : ∀ x : List Bool, x.length = q.chainLen + q.blockLen → (F x).length = q.chainLen)
  (hl : l.length ≤ T)

include hq hF hFl hl in
/-- **A round from a state.** -/
theorem stepK_adv2 (σ : QS) (hs : Good2 q σ) :
    stepK Mh (cgM q k T Mh.time) (advW2 q (hPw q k) l σ) =
      PMF.pure (advW2 q (hPw q k) l (gS2 q F σ)) := by
  have hs' := good_sw q hq σ hs
  have hg := good_gS2 q F hFl hq σ hs
  obtain ⟨b1, b2, b3, b4⟩ := good_len q _ hs' hq.1
  obtain ⟨g1, g2, g3, g4⟩ := good_len q _ hg hq.1
  have ht : (sw q σ).t.length = q.chainLen := hs'.2.2.1
  by_cases h0 : (sw q σ).P = []
  · have e1 : advW2 q (hPw q k) l σ = MultiTapeTM.frame [] ++
        encodeTuple [l, (sw q σ).P, (sw q σ).P', [false], (sw q σ).t, (sw q σ).c, (sw q σ).r] := by
      rw [advW2, advA, if_pos h0]; rfl
    have e2 : gS2 q F σ = sw q σ := by rw [gS2, if_pos h0]
    rw [e1, stepK_eq, e2]
    refine bind_eq_pure _ _ _ fun w hw => run_cgM_idle q k T _ w l _ _ _ _ _
      (MLoop.length_le_time_of_mem_run _ _ _ hw) ?_
    have := length_st8_le q k T [] l _ _ [false] _ _ _ (by simp) hl b1 b2 (by simp) ht b3 b4
    rw [stW8_eq, List.length_append] at this; omega
  · obtain ⟨hx, -⟩ := length_xIn q _ hs' h0 hq.1
    have e1 : advW2 q (hPw q k) l σ = MultiTapeTM.frame (hin (hPw q k) l (xIn q (sw q σ))) ++
        encodeTuple [l, (sw q σ).P.drop q.blockLen, (sw q σ).P', [true], (sw q σ).t,
          xIn q (sw q σ) ++ (sw q σ).c, (sw q σ).r] := by
      rw [advW2, advA, if_neg h0]; rfl
    have e2 : gS2 q F σ = ⟨(sw q σ).P.drop q.blockLen, (sw q σ).P', F (xIn q (sw q σ)),
        xIn q (sw q σ) ++ (sw q σ).c, (sw q σ).r⟩ := by rw [gS2, if_neg h0]
    rw [e2] at g1 g2 g3 g4
    dsimp only at g1 g2 g3 g4
    rw [e1, stepK_eq, e2]
    refine bind_eq_pure _ _ _ fun w hw => ?_
    have hw' := hF _ hx w hw
    have hlen := MLoop.length_le_time_of_mem_run _ _ _ hw
    rw [hw'] at hlen ⊢
    rw [Prog.length_frame] at hlen
    refine run_cgM_act q k T _ _ l _ _ _ _ _ hlen ?_
    have := length_st8_le q k T [] l _ _ [true] _ _ _ (by simp) hl g1 g2 (by simp) ht g3 g4
    rw [stW8_eq, List.length_append] at this; omega

include hl in
/-- **The set-up round.** -/
theorem stepK_init2 (P P' : List Bool) (hP : P.length ≤ recMax q) (hP' : P'.length ≤ recMax q) :
    stepK Mh (cgM q k T Mh.time) (encodeTuple [l, l, P, P']) =
      PMF.pure (advW2 q (hPw q k) l ⟨P, P', q.iv, [], []⟩) := by
  rw [Prog.encodeTuple_cons, stepK_eq]
  exact bind_eq_pure _ _ _ fun w hw => run_cgM_init q k T _ w l P P'
    (MLoop.length_le_time_of_mem_run _ _ _ hw) hl hP hP'

theorem advW2_frame (pwh : List Bool) (σ : QS) : ∃ u r, advW2 q pwh l σ = MultiTapeTM.frame u ++ r := by
  unfold advW2 advA; split_ifs
  · exact ⟨_, _, stW8_eq ..⟩
  · exact ⟨_, _, stW8_eq ..⟩

include hq hF hFl hl in
/-- **The law of the loop machine of the two chains.** -/
theorem run_hashQ (P P' : List Bool) (hG : Good2 q ⟨P, P', q.iv, [], []⟩) :
    (hashQ q k Mh T).run (encodeTuple [l, l, P, P']) =
      (scM q k T).run (advW2 q (hPw q k) l ((gS2 q F)^[nQ q - 1] ⟨P, P', q.iv, [], []⟩)) := by
  have p1 : P.length ≤ recMax q := (good_len q _ hG hq.1).1
  have p2 : P'.length ≤ recMax q := (good_len q _ hG hq.1).2.1
  set R := cgM q k T Mh.time
  set s0 : QS := ⟨P, P', q.iv, [], []⟩
  set K := nQ q with hK
  set x0 := encodeTuple [l, l, P, P']
  have hgood : ∀ i, Good2 q ((gS2 q F)^[i] s0) := by
    intro i
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact good_gS2 q F hFl hq _ ih
  let Inv : ℕ → List Bool → Prop := fun j x =>
    (j = K ∧ x = x0) ∨ ∃ i, i + j + 1 = K ∧ x = advW2 q (hPw q k) l ((gS2 q F)^[i] s0)
  have hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
      ((Mh.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)) = stepK Mh R x := by
    intro j x _
    by_cases hx : x = x0
    · refine ⟨_, _, hx.trans (Prog.encodeTuple_cons _ _), ?_⟩
      rw [hx, show x0 = _ from Prog.encodeTuple_cons _ _, stepK_eq]
    · rcases ‹Inv (j + 1) x› with ⟨-, h⟩ | ⟨i, -, rfl⟩
      · exact absurd h hx
      · obtain ⟨u, r, e⟩ := advW2_frame q l (hPw q k) ((gS2 q F)^[i] s0)
        exact ⟨u, r, e, by rw [e, stepK_eq]⟩
  have hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ (stepK Mh R x).support, Inv j y := by
    rintro j x (⟨hj, rfl⟩ | ⟨i, hi, rfl⟩) y hy
    · rw [stepK_init2 q k Mh l T hl P P' p1 p2, PMF.support_pure, Set.mem_singleton_iff] at hy
      exact Or.inr ⟨0, by omega, hy⟩
    · rw [stepK_adv2 q k Mh F l T hq hF hFl hl _ (hgood i), PMF.support_pure,
        Set.mem_singleton_iff, ← Function.iterate_succ_apply' (gS2 q F)] at hy
      exact Or.inr ⟨i + 1, by omega, hy⟩
  have hk : ∀ j i, i + j + 1 = K →
      Iterate.kpow (stepK Mh R) j (advW2 q (hPw q k) l ((gS2 q F)^[i] s0)) =
        PMF.pure (advW2 q (hPw q k) l ((gS2 q F)^[K - 1] s0)) := by
    intro j
    induction j with
    | zero => intro i hi; rw [Iterate.kpow, show i = K - 1 by omega]
    | succ j ih =>
      intro i hi
      show (stepK Mh R _).bind _ = _
      rw [stepK_adv2 q k Mh F l T hq hF hFl hl _ (hgood i), PMF.pure_bind,
        ← Function.iterate_succ_apply' (gS2 q F)]
      exact ih (i + 1) (by omega)
  have hx0 : x0.length ≤ x0B q T := by
    simp only [x0, length_encodeTuple, List.map, List.sum_cons, List.sum_nil, x0B]; omega
  rw [hashQ, MLoop.run_loopMachine (stepK Mh R) Inv hround hinv _ K x0 (Or.inl ⟨rfl, rfl⟩) hx0]
  have hK1 : K = 2 * numBlocks q q.maxLen + 1 := rfl
  have hkK : Iterate.kpow (stepK Mh R) K x0 =
      PMF.pure (advW2 q (hPw q k) l ((gS2 q F)^[K - 1] s0)) := by
    rw [hK1]
    show (stepK Mh R x0).bind _ = _
    rw [stepK_init2 q k Mh l T hl P P' p1 p2, PMF.pure_bind]
    exact hk _ 0 (by omega)
  rw [hkK, PMF.pure_bind]

end Rounds

end Foundations.MerkleDamgard.MDQ
