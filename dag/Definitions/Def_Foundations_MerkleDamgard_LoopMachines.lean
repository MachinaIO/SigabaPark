import Definitions.Def_Foundations_MerkleDamgard_LoopProgs

/-!
# The Merkle–Damgård function with one re-entered copy of the compression machine

Boneh–Shoup (v0.6), Section 8.4, Fig. 8.5 (p. 296): `H_MD(M) = t_s`, `t_0 = IV`,
`t_i = h(t_{i-1} ‖ m_i)` over the blocks of `M ‖ PB`. The existential implementation of
`Foundations.MerkleDamgard.impl_exists` is a table machine (cost exponential in the clock of the
compression function's generator). Here the hash machine is the **loop machine**
`MLoop.loopMachine Mh R Q N K` (`Def_Foundations_MachineLoop`) with explicit glue:

* `Mh`, the hash machine of the compression implementation, re-entered in every round;
* `R = rM`, the compiled tape program `rProg` (`Def_Foundations_MerkleDamgard_LoopProgs`): in the
  first round it pads the message (`padP`) and sets `t := IV`; in each later round it takes the
  output `frame t'` of `Mh` as the new chaining value (if the round was active), cuts the next
  `ℓ`-bit block and writes the next input `encodeTuple [pw_h, Λ, t ‖ m]` of `Mh`, or goes idle
  when the message is exhausted (`advW`);
* `Q = qM`, the compiled program `qProg` writing `frame t_s = encodeTuple [t_s]`;
* `K = numBlocks L + 1` rounds (one set-up round, then at most `numBlocks L` blocks; the extra
  rounds are idle).

The state word between rounds is `encodeTuple [u, Λ, P, a, t]` (`stW`): next hash input,
system parameter, remaining padded message, flag, chaining value.

## Main results

* `run_hashM`: on `encodeTuple [pw_MD, Λ, M]` with `|Λ| ≤ T`, `|M| ≤ L`, if `Mh` computes the
  compression function `F` on `(n+ℓ)`-bit inputs (`0 < n`) with `n`-bit outputs, the loop machine
  outputs `encodeTuple [mdHash q F M]`.
* `mdLoopImpl`, `isMD_mdLoopImpl`: the implementation (`P` = a constant parameter rewriting, then
  the generator of `implh`; `H` = the loop machine) satisfies `IsMD`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleDamgard.MDL

open SigabaNeo SigabaNeo.Tape Cslib Turing

/-! ### Lengths -/

theorem length_encodeTuple : ∀ xs : List (List Bool),
    (encodeTuple xs).length = (xs.map fun x => 2 * x.length + 1).sum
  | [] => rfl
  | x :: xs => by
    rw [Prog.encodeTuple_cons, List.length_append, Prog.length_frame, length_encodeTuple xs]
    simp

section Bounds

variable (q : Params) (k secBits : ℕ)

/-- The padded messages have at most `numBlocks L · ℓ` bits. -/
def padMax : ℕ := numBlocks q q.maxLen * q.blockLen

/-- A bound on the state words, for system parameters of at most `T` bits. -/
def stBound (T : ℕ) : ℕ :=
  2 * (2 * ((hPw q k).length + T + q.chainLen + q.blockLen) + 3) + 2 * T + 2 * padMax q + 2 +
    2 * q.chainLen + 5

/-- A bound on the inputs `encodeTuple [pw_MD, Λ, M]`. -/
def x0Bound (T : ℕ) : ℕ := 2 * (mdPw q secBits).length + 2 * T + 2 * q.maxLen + 3

/-- A bound on the inputs of `R`, for hash outputs of at most `H` bits. -/
def rBound (T H : ℕ) : ℕ := 2 * H + 1 + x0Bound q secBits T + stBound q k T

theorem length_stW_le (T : ℕ) (u l p a t : List Bool)
    (hu : u.length ≤ 2 * ((hPw q k).length + T + q.chainLen + q.blockLen) + 3)
    (hl : l.length ≤ T) (hp : p.length ≤ padMax q) (ha : a.length ≤ 1)
    (ht : t.length = q.chainLen) : (stW u l p a t).length ≤ stBound q k T := by
  simp only [stW, length_encodeTuple, List.map, List.sum_cons, List.sum_nil, stBound]
  omega

theorem length_advW_le (T : ℕ) (l p t : List Bool) (hl : l.length ≤ T) (hp : p.length ≤ padMax q)
    (ht : t.length = q.chainLen) : (advW q (hPw q k) l p t).length ≤ stBound q k T := by
  unfold advW
  split_ifs
  · exact length_stW_le q k T _ _ _ _ _ (by simp) hl (by simp) (by simp) ht
  · refine length_stW_le q k T _ _ _ _ _ ?_ hl (by simp only [List.length_drop]; omega) (by simp) ht
    simp only [hin, length_encodeTuple, List.map, List.sum_cons, List.sum_nil, List.length_append,
      List.length_take]
    omega

end Bounds

/-! ### The machines -/

section Machines

variable (q : Params) (k secBits : ℕ)

/-- **The glue machine `R`**: the compiled `rProg` on inputs of at most `rBound T H` bits. -/
noncomputable def rM (T H : ℕ) : Machine := XProg.toMachineT (rProg q (hPw q k)) 0 9 (rBound q k secBits T H)

/-- **The final machine `Q`**: the compiled `qProg` on state words. -/
noncomputable def qM (T : ℕ) : Machine := XProg.toMachineT qProg 0 9 (stBound q k T)

/-- The number of rounds: one set-up round, then one per block. -/
def nRounds : ℕ := numBlocks q q.maxLen + 1

/-- **The Merkle–Damgård hash machine** over the compression machine `Mh`, for system parameters
of at most `T` bits. -/
noncomputable def hashM (Mh : Machine) (T : ℕ) : Machine :=
  MLoop.loopMachine Mh (rM q k secBits T Mh.time) (qM q k T) (x0Bound q secBits T) (nRounds q)

theorem run_toMachineT_pure {p : XProg 17} (hp : p.WF) (hc : p.CoinFree) (n : ℕ) (x : List Bool)
    (hx : x.length ≤ n) :
    (XProg.toMachineT p 0 9 n).run x = PMF.pure (Prog.run (XProg.flat p) (inputStore 0 x) 9) := by
  rw [XProg.run_toMachineT p hp 0 9 n x hx, Kit.law_eq_run_flat_of_coinFree p hc, PMF.pure_map]

theorem run_rM_init (T H : ℕ) (w l M : List Bool) (hw : w.length ≤ H) (hl : l.length ≤ T)
    (hM : M.length ≤ q.maxLen) :
    (rM q k secBits T H).run (MultiTapeTM.frame w ++ encodeTuple [l, M]) =
      PMF.pure (advW q (hPw q k) l (pad q M) q.iv) := by
  rw [rM, run_toMachineT_pure (wf_rProg _ _) (coinFree_rProg _ _), run_rProg_init q _ _ _ _ hM]
  simp only [List.length_append, Prog.length_frame, length_encodeTuple, List.map, List.sum_cons,
    List.sum_nil, rBound, x0Bound]
  omega

theorem run_rM_act (T H : ℕ) (t' l p t : List Bool) (hw : 2 * t'.length + 1 ≤ H)
    (hl : (stR l p [true] t).length ≤ stBound q k T) :
    (rM q k secBits T H).run (MultiTapeTM.frame (MultiTapeTM.frame t') ++ stR l p [true] t) =
      PMF.pure (advW q (hPw q k) l p t') := by
  rw [rM, run_toMachineT_pure (wf_rProg _ _) (coinFree_rProg _ _), run_rProg_act]
  simp only [List.length_append, Prog.length_frame, rBound]
  omega

theorem run_rM_idle (T H : ℕ) (w l p t : List Bool) (hw : w.length ≤ H)
    (hl : (stR l p [false] t).length ≤ stBound q k T) :
    (rM q k secBits T H).run (MultiTapeTM.frame w ++ stR l p [false] t) =
      PMF.pure (advW q (hPw q k) l p t) := by
  rw [rM, run_toMachineT_pure (wf_rProg _ _) (coinFree_rProg _ _), run_rProg_idle]
  simp only [List.length_append, Prog.length_frame, rBound]
  omega

theorem run_qM (T : ℕ) (u l p a t : List Bool) (h : (stW u l p a t).length ≤ stBound q k T) :
    (qM q k T).run (stW u l p a t) = PMF.pure (MultiTapeTM.frame t) := by
  rw [qM, run_toMachineT_pure wf_qProg coinFree_qProg _ _ h, run_qProg]

end Machines

/-! ### The rounds -/

section Rounds

open Classical in
/-- **The kernel of one round**: `Mh` on the first frame, then `R` on its output followed by the
rest of the word. -/
noncomputable def stepK (Mh R : Machine) (x : List Bool) : PMF (List Bool) :=
  if h : ∃ pr : List Bool × List Bool, x = MultiTapeTM.frame pr.1 ++ pr.2 then
    (Mh.run h.choose.1).bind fun w => R.run (MultiTapeTM.frame w ++ h.choose.2)
  else PMF.pure x

theorem stepK_eq (Mh R : Machine) (u r : List Bool) :
    stepK Mh R (MultiTapeTM.frame u ++ r) =
      (Mh.run u).bind fun w => R.run (MultiTapeTM.frame w ++ r) := by
  have h : ∃ pr : List Bool × List Bool, MultiTapeTM.frame u ++ r =
      MultiTapeTM.frame pr.1 ++ pr.2 := ⟨(u, r), rfl⟩
  rw [stepK, dif_pos h]
  obtain ⟨e1, e2⟩ := MultiTapeTM.frame_append_inj h.choose_spec
  rw [← e1, ← e2]

theorem bind_eq_pure {α β : Type} (μ : PMF α) (f : α → PMF β) (y : β)
    (h : ∀ a ∈ μ.support, f a = PMF.pure y) : μ.bind f = PMF.pure y := by
  rw [Probability.PMF.bind_congr_on_support μ f (fun _ => PMF.pure y) h, PMF.bind_const]

variable (q : Params) (k secBits : ℕ) (Mh : Machine) (F : List Bool → List Bool) (l : List Bool)
  (T : ℕ)

/-- The abstract round on (remaining padded message, chaining value). -/
def gS (s : List Bool × List Bool) : List Bool × List Bool :=
  if s.1 = [] then s else (s.1.drop q.blockLen, F (s.2 ++ s.1.take q.blockLen))

/-- The invariant of the abstract rounds. -/
def Good (s : List Bool × List Bool) : Prop :=
  q.blockLen ∣ s.1.length ∧ s.1.length ≤ padMax q ∧ s.2.length = q.chainLen

theorem good_gS (hFl : ∀ x : List Bool, x.length = q.chainLen + q.blockLen →
    (F x).length = q.chainLen) (s : List Bool × List Bool) (hs : Good q s) :
    Good q (gS q F s) := by
  obtain ⟨h1, h2, h3⟩ := hs
  unfold gS
  split_ifs with h0
  · exact ⟨h1, h2, h3⟩
  · have hpos : 0 < s.1.length := List.length_pos_iff.mpr h0
    obtain ⟨c, hc⟩ := h1
    have hc1 : q.blockLen ≤ s.1.length := by
      rcases c with _ | c
      · omega
      · rw [hc, Nat.mul_succ]; omega
    refine ⟨⟨c - 1, ?_⟩, ?_, hFl _ ?_⟩
    · simp only [List.length_drop, hc, Nat.mul_sub_one]
    · simp only [List.length_drop]; omega
    · simp only [List.length_append, List.length_take]; omega

theorem iter_gS (hℓ : 0 < q.blockLen) : ∀ (m : ℕ) (P t : List Bool), P.length = m * q.blockLen →
    ∀ j, m ≤ j → (gS q F)^[j] (P, t) = ([], chain F t (blocksAux q.blockLen m P))
  | 0, P, t, hP, j, _ => by
    have : P = [] := List.length_eq_zero_iff.mp (by simpa using hP)
    subst this
    have hfix : ∀ j, (gS q F)^[j] ([], t) = ([], t) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply, show gS q F ([], t) = ([], t) by simp [gS], ih]
    rw [hfix]; rfl
  | m + 1, P, t, hP, j, hj => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h0 : P ≠ [] := by
      intro h; subst h; simp at hP; nlinarith
    rw [Function.iterate_succ_apply, show gS q F (P, t) =
      (P.drop q.blockLen, F (t ++ P.take q.blockLen)) by simp [gS, h0],
      iter_gS hℓ m _ _ (by simp only [List.length_drop, hP]; rw [Nat.succ_mul]; omega) j (by omega)]
    rfl

variable (hq : q.Valid) (hn : 0 < q.chainLen)
  (hF : ∀ x : List Bool, x.length = q.chainLen + q.blockLen →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, x])).support, w = MultiTapeTM.frame (F x))
  (hl : l.length ≤ T)

include hF hl in
/-- **A round from a state.** -/
theorem stepK_adv (s : List Bool × List Bool) (hs : Good q s) :
    stepK Mh (rM q k secBits T Mh.time) (advW q (hPw q k) l s.1 s.2) =
      PMF.pure (advW q (hPw q k) l (gS q F s).1 (gS q F s).2) := by
  obtain ⟨⟨c, hc⟩, h2, h3⟩ := hs
  obtain ⟨P, t⟩ := s
  simp only at hc h2 h3 ⊢
  by_cases h0 : P = []
  · subst h0
    simp only [advW, if_true, gS, stW_eq, stepK_eq]
    refine bind_eq_pure _ _ _ fun w hw => run_rM_idle q k secBits T _ w l [] t
      (MLoop.length_le_time_of_mem_run _ _ _ hw) ?_
    have := length_stW_le q k T [] l [] [false] t (by simp) hl (by simp) (by simp) h3
    rw [stW_eq, List.length_append] at this; omega
  · have hc1 : q.blockLen ≤ P.length := by
      rcases c with _ | c
      · simp at hc; exact absurd hc h0
      · rw [hc, Nat.mul_succ]; omega
    have hx : (t ++ P.take q.blockLen).length = q.chainLen + q.blockLen := by
      simp only [List.length_append, List.length_take]; omega
    simp only [advW, if_neg h0, gS, stW_eq, stepK_eq, hin]
    refine bind_eq_pure _ _ _ fun w hw => ?_
    have hw' := hF _ hx w hw
    have hlen := MLoop.length_le_time_of_mem_run _ _ _ hw
    rw [hw'] at hlen ⊢
    rw [Prog.length_frame] at hlen
    refine run_rM_act q k secBits T _ _ l _ t hlen ?_
    have hu : (hin (hPw q k) l (t ++ P.take q.blockLen)).length ≤
        2 * ((hPw q k).length + T + q.chainLen + q.blockLen) + 3 := by
      simp only [hin, length_encodeTuple, List.map, List.sum_cons, List.sum_nil, hx]
      omega
    have hd : (P.drop q.blockLen).length ≤ padMax q := by simp only [List.length_drop]; omega
    have := length_stW_le q k T (hin (hPw q k) l (t ++ P.take q.blockLen)) l
      (P.drop q.blockLen) [true] t hu hl hd (by simp) h3
    rw [stW_eq, List.length_append] at this; omega

include hl in
/-- **The set-up round.** -/
theorem stepK_init (M : List Bool) (hM : M.length ≤ q.maxLen) :
    stepK Mh (rM q k secBits T Mh.time) (encodeTuple [mdPw q secBits, l, M]) =
      PMF.pure (advW q (hPw q k) l (pad q M) q.iv) := by
  rw [Prog.encodeTuple_cons, stepK_eq]
  exact bind_eq_pure _ _ _ fun w hw => run_rM_init q k secBits T _ w l M
    (MLoop.length_le_time_of_mem_run _ _ _ hw) hl hM

end Rounds

theorem numBlocks_mono (q : Params) {a b : ℕ} (h : a ≤ b) : numBlocks q a ≤ numBlocks q b :=
  Nat.div_le_div_right (by omega)

theorem advW_frame (q : Params) (pwh l p t : List Bool) :
    ∃ u r, advW q pwh l p t = MultiTapeTM.frame u ++ r := by
  unfold advW; split_ifs
  · exact ⟨_, _, stW_eq ..⟩
  · exact ⟨_, _, stW_eq ..⟩

section Law

variable (q : Params) (k secBits : ℕ) (Mh : Machine) (F : List Bool → List Bool) (l : List Bool)
  (T : ℕ)

/-- **The law of the Merkle–Damgård loop machine**: on `encodeTuple [pw_MD, Λ, M]` it outputs
`encodeTuple [mdHash q F M]`, if `Mh` computes `F` on the `(n+ℓ)`-bit inputs `encodeTuple
[pw_h, Λ, x]` (outputs `frame (F x)`, `|F x| = n`). -/
theorem run_hashM (hq : q.Valid)
    (hF : ∀ x : List Bool, x.length = q.chainLen + q.blockLen →
      ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, x])).support, w = MultiTapeTM.frame (F x))
    (hFl : ∀ x : List Bool, x.length = q.chainLen + q.blockLen → (F x).length = q.chainLen)
    (hl : l.length ≤ T) (M : List Bool) (hM : M.length ≤ q.maxLen) :
    (hashM q k secBits Mh T).run (encodeTuple [mdPw q secBits, l, M]) =
      PMF.pure (encodeTuple [mdHash q F M]) := by
  set R := rM q k secBits T Mh.time
  set s0 : List Bool × List Bool := (pad q M, q.iv)
  set K := nRounds q with hK
  set x0 := encodeTuple [mdPw q secBits, l, M]
  have hℓ : 0 < q.blockLen := hq.1
  have hplen := length_pad q hℓ M
  have hgood : ∀ i, Good q ((gS q F)^[i] s0) := by
    intro i
    induction i with
    | zero =>
      refine ⟨⟨numBlocks q M.length, by show (pad q M).length = _; rw [hplen, Nat.mul_comm]⟩, ?_, hq.2.2.1⟩
      show (pad q M).length ≤ padMax q
      rw [hplen, padMax]
      exact Nat.mul_le_mul_right _ (numBlocks_mono q hM)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact good_gS q F hFl _ ih
  let Inv : ℕ → List Bool → Prop := fun j x =>
    (j = K ∧ x = x0) ∨ ∃ i, i + j + 1 = K ∧ x = advW q (hPw q k) l ((gS q F)^[i] s0).1 ((gS q F)^[i] s0).2
  have hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
      ((Mh.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)) = stepK Mh R x := by
    intro j x _
    by_cases hx : x = x0
    · refine ⟨_, _, hx.trans (Prog.encodeTuple_cons _ _), ?_⟩
      rw [hx, show x0 = _ from Prog.encodeTuple_cons _ _, stepK_eq]
    · rcases ‹Inv (j + 1) x› with ⟨-, h⟩ | ⟨i, -, rfl⟩
      · exact absurd h hx
      · obtain ⟨u, r, e⟩ := advW_frame q (hPw q k) l ((gS q F)^[i] s0).1 ((gS q F)^[i] s0).2
        exact ⟨u, r, e, by rw [e, stepK_eq]⟩
  have hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ (stepK Mh R x).support, Inv j y := by
    rintro j x (⟨hj, rfl⟩ | ⟨i, hi, rfl⟩) y hy
    · rw [stepK_init q k secBits Mh l T hl M hM, PMF.support_pure, Set.mem_singleton_iff] at hy
      exact Or.inr ⟨0, by omega, hy⟩
    · rw [stepK_adv q k secBits Mh F l T hF hl _ (hgood i), PMF.support_pure,
        Set.mem_singleton_iff, ← Function.iterate_succ_apply' (gS q F)] at hy
      exact Or.inr ⟨i + 1, by omega, hy⟩
  have hk : ∀ j i, i + j + 1 = K →
      Iterate.kpow (stepK Mh R) j (advW q (hPw q k) l ((gS q F)^[i] s0).1 ((gS q F)^[i] s0).2) =
        PMF.pure (advW q (hPw q k) l ((gS q F)^[K - 1] s0).1 ((gS q F)^[K - 1] s0).2) := by
    intro j
    induction j with
    | zero => intro i hi; rw [Iterate.kpow, show i = K - 1 by omega]
    | succ j ih =>
      intro i hi
      show (stepK Mh R _).bind _ = _
      rw [stepK_adv q k secBits Mh F l T hF hl _ (hgood i), PMF.pure_bind,
        ← Function.iterate_succ_apply' (gS q F)]
      exact ih (i + 1) (by omega)
  have hx0 : x0.length ≤ x0Bound q secBits T := by
    simp only [x0, length_encodeTuple, List.map, List.sum_cons, List.sum_nil, x0Bound]; omega
  rw [hashM, MLoop.run_loopMachine (stepK Mh R) Inv hround hinv _ K x0 (Or.inl ⟨rfl, rfl⟩) hx0]
  have hK1 : K = numBlocks q q.maxLen + 1 := rfl
  have hkK : Iterate.kpow (stepK Mh R) K x0 =
      PMF.pure (advW q (hPw q k) l ((gS q F)^[K - 1] s0).1 ((gS q F)^[K - 1] s0).2) := by
    rw [hK1]
    show (stepK Mh R x0).bind _ = _
    rw [stepK_init q k secBits Mh l T hl M hM, PMF.pure_bind]
    exact hk _ 0 (by omega)
  have hfin : (gS q F)^[K - 1] s0 = ([], mdHash q F M) := by
    rw [iter_gS q F hℓ (numBlocks q M.length) (pad q M) q.iv hplen (K - 1)
      (by rw [hK1]; simpa using numBlocks_mono q hM)]
    congr 1
    unfold mdHash blocks
    rw [hplen, Nat.mul_div_cancel _ hℓ]
  rw [hkK, PMF.pure_bind, hfin]
  simp only [advW, if_true]
  rw [run_qM q k T _ _ _ _ _ (length_stW_le q k T _ _ _ _ _ (by simp) hl (by simp) (by simp)
    (length_mdHash q hq F hFl M)), Prog.encodeTuple_single]

end Law

/-! ### The implementation -/

section Impl

variable (q : Params) (k secBits : ℕ)

/-- **The parameter rewriting** `encodeTuple [pw_MD] ↦ encodeTuple [pw_h]` (a constant). -/
noncomputable def setM : Machine :=
  XProg.toMachineT (.prog (Prog.putW (9 : Fin 17) (encodeTuple [hPw q k]))) 0 9
    (encodeTuple [mdPw q secBits]).length

theorem run_setM :
    (setM q k secBits).run (encodeTuple [mdPw q secBits]) = PMF.pure (encodeTuple [hPw q k]) := by
  rw [setM, run_toMachineT_pure (by exact Prog.wf_putW _ _) (by exact Prog.coinFree_putW _ _) _ _ le_rfl]
  simp [XProg.flat, Prog.run_putW]

theorem deterministic_setM : (setM q k secBits).Deterministic :=
  XProg.deterministic_toMachineT _ (by exact Prog.coinFree_putW _ _) _ _ _

theorem deterministic_hashM (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (hashM q k secBits Mh T).Deterministic :=
  MLoop.deterministic_loopMachine _ _ _ hMh (XProg.deterministic_toMachineT _ (coinFree_rProg _ _) _ _ _)
    (XProg.deterministic_toMachineT _ coinFree_qProg _ _ _) _ _

/-- **The Merkle–Damgård implementation with the loop machine**: `P` = the parameter rewriting
then the generator of `implh`; `H` = the loop machine over the hash machine of `implh`. -/
noncomputable def mdLoopImpl (implh : Impl CRHash.sig) : Impl CRHash.sig where
  machine a := if a = CRHash.Alg.setup then
      (setM q k secBits).andThenLin (implh.machine CRHash.Alg.setup)
    else hashM q k secBits (implh.machine CRHash.Alg.hash) (setupTime implh)
  deterministic a ha := by
    by_cases h : a = CRHash.Alg.setup
    · subst h; exact absurd ha (by decide)
    · simp only [h, ite_false]
      exact deterministic_hashM q k secBits _ (implh.deterministic CRHash.Alg.hash rfl) _

theorem eq_frame_of_decode (w y : List Bool) (h : (decodeTuple 1 w).getD 0 [] = y) (hy : y ≠ []) :
    w = MultiTapeTM.frame y := by
  unfold decodeTuple at h
  split_ifs at h with hex
  · obtain ⟨hl, he⟩ := Classical.choose_spec hex
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
    rw [ha] at h he
    simp only [List.getD_cons_zero] at h
    rw [← he, h, Prog.encodeTuple_single]
  · simp at h; subst h; exact absurd rfl hy

/-- **The implementation satisfies `IsMD`** (for `n > 0`). -/
theorem isMD_mdLoopImpl (hq : q.Valid) (hn : 0 < q.chainLen) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hfl : ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ x : List Bool,
      x.length = q.chainLen + q.blockLen → (f Λ x).length = q.chainLen) :
    IsMD q k secBits implh (mdLoopImpl q k secBits implh) f := by
  have hm0 : (mdLoopImpl q k secBits implh).machine CRHash.Alg.setup =
      (setM q k secBits).andThenLin (implh.machine CRHash.Alg.setup) := by simp [mdLoopImpl]
  have hm1 : (mdLoopImpl q k secBits implh).machine CRHash.Alg.hash =
      hashM q k secBits (implh.machine CRHash.Alg.hash) (setupTime implh) := by
    simp [mdLoopImpl, CRHash.Alg.hash, CRHash.Alg.setup]
  refine ⟨hc, ?_, ?_⟩
  · simp only [CRHash.setup, out1, Impl.run]
    rw [hm0, Machine.run_andThenLin, show CRHash.paramsWord (mdParams q secBits) = mdPw q secBits
      from rfl, run_setM, PMF.pure_bind]
    rfl
  · intro Λ hΛ M hM
    have hT := length_le_of_mem_setup _ implh Λ hΛ
    have hF : ∀ x : List Bool, x.length = q.chainLen + q.blockLen →
        ∀ w ∈ ((implh.machine CRHash.Alg.hash).run (encodeTuple [hPw q k, Λ, x])).support,
          w = MultiTapeTM.frame (f Λ x) := by
      intro x hx w hw
      have h := hc Λ hΛ x hx
      simp only [CRHash.hash, out1, Impl.run, PMF.map_comp, crhash_outputs_length] at h
      have hmem : (Function.comp (fun out => out.getD 0 []) (decodeTuple 1)) w ∈
          (PMF.pure (f Λ x)).support := by
        rw [← h]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
      rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
      refine eq_frame_of_decode w _ hmem ?_
      intro h0
      have := hfl Λ hΛ x hx
      rw [h0] at this; simp at this; omega
    simp only [CRHash.hash, out1, Impl.run]
    rw [hm1, show CRHash.paramsWord (mdParams q secBits) = mdPw q secBits from rfl,
      run_hashM q k secBits _ (f Λ) Λ _ hq hF (hfl Λ hΛ) hT M hM, PMF.pure_map, PMF.pure_map,
      crhash_outputs_length]
    have hdec := decodeTuple_encodeTuple [mdHash q (f Λ) M]
    simp only [List.length_cons, List.length_nil] at hdec
    rw [hdec]
    rfl

end Impl

end Foundations.MerkleDamgard.MDL
