import Definitions.Def_Foundations_StreamCipher_Machines
import Definitions.Def_Foundations_Impl_PRFMAC
import SigabaNeoStd.Machines.AlmostConst
import SigabaNeoStd.Machines.Guarded
import Mathlib.Data.Set.Finite.List

/-!
# Fixed glue machines

`Foundations.Glue`: every word function `h`, restricted to inputs at most `L` long (a fixed word
`d` on longer inputs), is computed by a deterministic machine (`fixM L h d`, `run_fixM`); every
randomized word function `w ↦ h x w` of `m` fair coins likewise (`randM L m h d`, `run_randM`).
These are the core's guarded almost-constant machines (`Machine.exists_guarded`,
`Machine.exists_randomized_of_almostConst`): their descriptions are tables, so their costs are
large, but they depend only on `L`, `h`, `d` (and `m`). In the constructions below `h` never
depends on the sub-implementation whose machine is called, so these costs are constants.

Also: `decL` (the tuple a word encodes, the empty list otherwise), length bounds for tuples, and
`out1_eq_map` (the output variable of a one-output algorithm).

# The MAC `I_F` of a PRF as explicit machines

Boneh–Shoup (v0.6), Section 6.3 (Theorem 6.2): `S(k, m) = F(k, m)`, `V(k, m, t) = [F(k, m) = t]`.
For **any** implementation `f` of `Foundations.PRF` (well formed), this file builds the machines
(`macImpl`) and proves the laws `IsPRFMacImpl` (`Def_Foundations_Impl_PRFMAC`) with a cost
linear in that of `f`:

* `S = Pₛ ⨟ F` (`Machine.andThenLin`): the fixed machine `Pₛ` maps `encodeTuple [pw, k, m]` to
  `encodeTuple [pwF, k, m]`, then the machine of `F` runs; its output is that of `F`.
* `V` for `m ≥ 1` output bits: `Carry.carry Pᵥ F Qᵥ n`: `Pᵥ` maps `encodeTuple [pw, k, m, t]` to
  `encodeTuple [encodeTuple [pwF, k, m], t']`, with `t' = t` if `|t| = m` and `t' = 0^{m+1}`
  otherwise (inputs too long for its table also give a `t'` of `m + 1` bits); `F` runs on the first
  word with `t'` carried along (`Carry.onFirst`); `Qᵥ` maps `encodeTuple [w, t']` to
  `encodeTuple [[decide (dec1 w = t')]]`. A well-formed `F` outputs `w = frame y` with `|y| = m`
  (`StreamCipher.frame_dec1`), so every word `Qᵥ` reads is short.
* `V` for `m = 0`: the fixed machine deciding `t = []`.

Cost (`cost_macImpl_le`): `MAC.cost ≤ macC · PRF.cost f`, `macC` depending only on `λ, λ', κ, n, m`.
-/

set_option linter.deprecated false

namespace Foundations.Glue

open SigabaNeo Cslib Turing

/-- Two maps agreeing on the support. -/
theorem map_congr_supp {α β : Type} (μ : PMF α) {g g' : α → β}
    (h : ∀ a ∈ μ.support, g a = g' a) : μ.map g = μ.map g' := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact Probability.PMF.bind_congr_on_support _ _ _ (fun a ha => by simp [h a ha])

/-! ### Fixed machines -/

/-- `h` on inputs at most `L` long, `d` on longer ones. -/
def cut (L : ℕ) (h : List Bool → List Bool) (d : List Bool) (x : List Bool) : List Bool :=
  if x.length ≤ L then h x else d

theorem exists_fixM (L : ℕ) (h : List Bool → List Bool) (d : List Bool) :
    ∃ M : Machine, M.Deterministic ∧ ∀ x, M.run x = PMF.pure (cut L h d x) := by
  have hf : MultiTapeTM.ComputableTidilyInPolyTime (cut L h d) (Function.Embedding.refl (List Bool))
      (Function.Embedding.refl (List Bool)) := by
    refine computableTidilyInPolyTime_of_almostConst ⟨d, ?_⟩
    refine (List.finite_length_le Bool L).subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq, cut] at hx ⊢
    by_contra hc
    exact hx (if_neg hc)
  obtain ⟨M, hdet, hrun⟩ := Machine.exists_guarded hf L d
  refine ⟨M, hdet, fun x => ?_⟩
  rw [show x = Function.Embedding.refl (List Bool) x from rfl, hrun]
  congr 1
  simp only [guarded, Function.Embedding.refl_apply, cut]
  split_ifs <;> rfl

/-- **A fixed deterministic machine** computing `cut L h d`. -/
noncomputable def fixM (L : ℕ) (h : List Bool → List Bool) (d : List Bool) : Machine :=
  Classical.choose (exists_fixM L h d)

theorem deterministic_fixM (L : ℕ) (h : List Bool → List Bool) (d : List Bool) :
    (fixM L h d).Deterministic :=
  (Classical.choose_spec (exists_fixM L h d)).1

theorem run_fixM (L : ℕ) (h : List Bool → List Bool) (d : List Bool) (x : List Bool) :
    (fixM L h d).run x = PMF.pure (cut L h d x) :=
  (Classical.choose_spec (exists_fixM L h d)).2 x

theorem run_fixM_of_le {L : ℕ} (h : List Bool → List Bool) (d : List Bool) {x : List Bool}
    (hx : x.length ≤ L) : (fixM L h d).run x = PMF.pure (h x) := by
  rw [run_fixM, cut, if_pos hx]

/-- The randomized word function, cut to inputs at most `L` long and coins at most `m` long. -/
def rcut (L m : ℕ) (h : List Bool → List Bool → List Bool) (d : List Bool)
    (a : List Bool × List Bool) : List Bool :=
  if a.1.length ≤ L ∧ a.2.length ≤ m then h a.1 a.2 else d

theorem exists_randM (L m : ℕ) (h : List Bool → List Bool → List Bool) (d : List Bool) :
    ∃ M : Machine, ∀ x, x.length ≤ L →
      M.run x = (BitString.uniformList m).map (fun w => h x w) := by
  have hG : ∃ b : List Bool, {a | rcut L m h d a ≠ b}.Finite := by
    refine ⟨d, ((List.finite_length_le Bool L).prod (List.finite_length_le Bool m)).subset ?_⟩
    intro a ha
    simp only [Set.mem_setOf_eq, rcut] at ha
    simp only [Set.mem_prod, Set.mem_setOf_eq]
    by_contra hc
    exact ha (if_neg hc)
  obtain ⟨M, hM⟩ := Machine.exists_randomized_of_almostConst (encIn := Function.Embedding.refl _)
    (encOut := Function.Embedding.refl _) hG L m d
  refine ⟨M, fun x hx => ?_⟩
  have := hM x
  simp only [Function.Embedding.refl_apply] at this
  rw [this, if_pos hx]
  apply map_congr_supp
  intro w hw
  have hl := BitString.length_of_mem_support_uniformList hw
  simp [rcut, hx, hl]

/-- **A fixed randomized machine**: on inputs at most `L` long, `h x w` for `m` fair coins `w`. -/
noncomputable def randM (L m : ℕ) (h : List Bool → List Bool → List Bool) (d : List Bool) :
    Machine :=
  Classical.choose (exists_randM L m h d)

theorem run_randM {L m : ℕ} (h : List Bool → List Bool → List Bool) (d : List Bool)
    {x : List Bool} (hx : x.length ≤ L) :
    (randM L m h d).run x = (BitString.uniformList m).map (fun w => h x w) :=
  Classical.choose_spec (exists_randM L m h d) x hx

/-! ### Tuples -/

open Classical in
/-- The tuple a word encodes, the empty list if it encodes none. -/
noncomputable def decL (w : List Bool) : List (List Bool) :=
  if h : ∃ l : List (List Bool), encodeTuple l = w then Classical.choose h else []

@[simp] theorem decL_encodeTuple (l : List (List Bool)) : decL (encodeTuple l) = l := by
  have h : ∃ l' : List (List Bool), encodeTuple l' = encodeTuple l := ⟨l, rfl⟩
  unfold decL
  rw [dif_pos h]
  exact encodeTuple_injective (Classical.choose_spec h)

theorem length_encodeTuple (l : List (List Bool)) :
    (encodeTuple l).length = (l.map fun a => 2 * a.length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame, ih]
    simp

theorem length_encodeTuple_le (l : List (List Bool)) (n : ℕ) (h : ∀ a ∈ l, a.length ≤ n) :
    (encodeTuple l).length ≤ l.length * (2 * n + 1) := by
  induction l with
  | nil => simp [length_encodeTuple]
  | cons a l ih =>
    rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons]
    nlinarith

theorem length_encodeTuple_eq (l : List (List Bool)) (n : ℕ) (h : ∀ a ∈ l, a.length = n) :
    (encodeTuple l).length = l.length * (2 * n + 1) := by
  induction l with
  | nil => simp [length_encodeTuple]
  | cons a l ih =>
    rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons]
    rw [h1, h2]; ring

theorem encodeTuple_two (a b : List Bool) :
    encodeTuple [a, b] = MultiTapeTM.frame a ++ encodeTuple [b] := by
  rw [Tape.Prog.encodeTuple_cons]

/-! ### Output variables -/

/-- The output variable of an algorithm with one output. -/
theorem out1_eq_map {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig) (a : Alg)
    (h : (sig a).outputs.length = 1) (pw : List Bool) (xs : List (List Bool)) :
    out1 impl a pw xs =
      ((impl.machine a).run (encodeTuple (pw :: xs))).map StreamCipher.dec1 := by
  simp only [out1, Impl.run, PMF.map_comp, h]
  rfl

/-- A law whose image is constant on its support. -/
theorem map_eq_pure_of_support {α β : Type} (μ : PMF α) (g : α → β) (c : β)
    (h : ∀ a ∈ μ.support, g a = c) : μ.map g = PMF.pure c := by
  rw [show μ.map g = μ.map (fun _ => c) from map_congr_supp μ (fun a ha => h a ha)]
  exact PMF.map_const μ c

end Foundations.Glue

namespace Foundations.PRFMAC

open SigabaNeo Cslib Turing Glue

/-- The word decoded from a one-variable output. -/
theorem dec1_encodeTuple_single (a : List Bool) : StreamCipher.dec1 (encodeTuple [a]) = a := by
  simp only [StreamCipher.dec1]
  rw [show decodeTuple 1 (encodeTuple [a]) = [a] from decodeTuple_encodeTuple [a]]
  rfl

theorem length_four (a b c e : List Bool) :
    (encodeTuple [a, b, c, e]).length =
      2 * a.length + 2 * b.length + 2 * c.length + 2 * e.length + 4 := by
  simp only [length_encodeTuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem length_three (a b c : List Bool) :
    (encodeTuple [a, b, c]).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 := by
  simp only [length_encodeTuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem length_two (a b : List Bool) :
    (encodeTuple [a, b]).length = 2 * a.length + 2 * b.length + 2 := by
  simp only [length_encodeTuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

section Machines

variable (secBits secBits' keyLen inLen outLen : ℕ)

/-- The encoded parameters of the MAC. -/
def macPw : List Bool := MAC.paramsWord (params secBits keyLen inLen)

/-- The encoded parameters of the PRF. -/
def prfPw : List Bool := PRF.paramsWord (prfParams secBits' keyLen inLen outLen)

/-- The preparation of `S`: `encodeTuple [pw, k, m] ↦ encodeTuple [pwF, k, m]`. -/
noncomputable def signPrepF (x : List Bool) : List Bool :=
  encodeTuple [prfPw secBits' keyLen inLen outLen, (decL x).getD 1 [], (decL x).getD 2 []]

/-- The bound on the inputs of the preparation of `S`. -/
def signBound : ℕ := 2 * (macPw secBits keyLen inLen).length + 2 * keyLen + 2 * inLen + 3

/-- The fixed machine of the preparation of `S`. -/
noncomputable def signPrep : Machine :=
  fixM (signBound secBits keyLen inLen) (signPrepF secBits' keyLen inLen outLen) []

/-- **The machine of `S`**: the preparation, then the machine of `F`. -/
noncomputable def signM (G : Machine) : Machine :=
  (signPrep secBits secBits' keyLen inLen outLen).andThenLin G

theorem run_signM (G : Machine) (k m : List Bool) (hk : k.length = keyLen)
    (hm : m.length = inLen) :
    (signM secBits secBits' keyLen inLen outLen G).run
        (encodeTuple [macPw secBits keyLen inLen, k, m]) =
      G.run (encodeTuple [prfPw secBits' keyLen inLen outLen, k, m]) := by
  rw [signM, Machine.run_andThenLin, signPrep, run_fixM_of_le _ _
    (by rw [length_three, signBound]; omega), PMF.pure_bind, signPrepF, decL_encodeTuple]
  rfl

/-- A word of `m + 1` bits: never an output of a well-formed `F`. -/
def bad : List Bool := List.replicate (outLen + 1) false

/-- The preparation of `V`: `encodeTuple [pw, k, m, t] ↦ encodeTuple [encodeTuple [pwF, k, m], t']`,
`t' = t` if `|t| = m`, `t' = 0^{m+1}` otherwise. -/
noncomputable def verPrepF (x : List Bool) : List Bool :=
  encodeTuple [encodeTuple [prfPw secBits' keyLen inLen outLen, (decL x).getD 1 [],
      (decL x).getD 2 []],
    if ((decL x).getD 3 []).length = outLen then (decL x).getD 3 [] else bad outLen]

/-- The answer of the preparation of `V` on inputs too long for its table. -/
def verPrepD : List Bool :=
  encodeTuple [encodeTuple [prfPw secBits' keyLen inLen outLen, List.replicate keyLen false,
    List.replicate inLen false], bad outLen]

/-- The bound on the inputs of the preparation of `V`. -/
def verBound : ℕ :=
  2 * (macPw secBits keyLen inLen).length + 2 * keyLen + 2 * inLen + 2 * outLen + 4

/-- The fixed machine of the preparation of `V`. -/
noncomputable def verPrep : Machine :=
  fixM (verBound secBits keyLen inLen outLen) (verPrepF secBits' keyLen inLen outLen)
    (verPrepD secBits' keyLen inLen outLen)

/-- The post-processing of `V`: `encodeTuple [w, t'] ↦ encodeTuple [[dec1 w = t']]`. -/
noncomputable def verPostF (y : List Bool) : List Bool :=
  encodeTuple [[decide (StreamCipher.dec1 ((decL y).getD 0 []) = (decL y).getD 1 [])]]

/-- The fixed machine of the post-processing of `V`. -/
noncomputable def verPost : Machine := fixM (6 * outLen + 6) verPostF []

/-- The bound on the inputs of `onFirst`. -/
def verCarryBound : ℕ :=
  2 * (2 * (prfPw secBits' keyLen inLen outLen).length + 2 * keyLen + 2 * inLen + 3) +
    2 * (outLen + 1) + 2

/-- **The machine of `V`** (for `m ≥ 1`): the preparation, `F` with `t'` carried along, the
comparison. -/
noncomputable def verifyM (G : Machine) : Machine :=
  Carry.carry (verPrep secBits secBits' keyLen inLen outLen) G (verPost outLen)
    (verCarryBound secBits' keyLen inLen outLen)

/-- The decision of `V` for `m = 0`: `t = []`. -/
noncomputable def ver0F (x : List Bool) : List Bool :=
  encodeTuple [[decide ((decL x).getD 3 [] = [])]]

/-- **The machine of `V` for `m = 0`**: a fixed machine. -/
noncomputable def verify0M : Machine :=
  fixM (2 * (macPw secBits keyLen inLen).length + 2 * keyLen + 2 * inLen + 4) ver0F
    (encodeTuple [[false]])

theorem eval_eq_map (f : Impl PRF.sig) (k m : List Bool) :
    PRF.eval (prfParams secBits' keyLen inLen outLen) f k m =
      ((f.machine PRF.Alg.eval).run (encodeTuple [prfPw secBits' keyLen inLen outLen, k, m])).map
        StreamCipher.dec1 :=
  out1_eq_map f PRF.Alg.eval rfl _ _

/-- The output words of a well-formed `F` with `m ≥ 1` output bits. -/
theorem out_frame (f : Impl PRF.sig)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen inLen outLen) f) (hL : 0 < outLen)
    (k m : List Bool) (hk : k.length = keyLen) (hm : m.length = inLen) (w : List Bool)
    (hw : w ∈ ((f.machine PRF.Alg.eval).run
      (encodeTuple [prfPw secBits' keyLen inLen outLen, k, m])).support) :
    (StreamCipher.dec1 w).length = outLen ∧ w = MultiTapeTM.frame (StreamCipher.dec1 w) := by
  have hlen : (StreamCipher.dec1 w).length = outLen := by
    refine hWF k m hk hm _ ?_
    rw [eval_eq_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
  refine ⟨hlen, StreamCipher.frame_dec1 w ?_⟩
  intro h; rw [h] at hlen; simp at hlen; omega

/-- **The core law of `V`**: if the preparation outputs `encodeTuple [encodeTuple [pwF, k, m], t']`
with `|t'| ≤ m + 1`, `V` outputs `encodeTuple [[F(k, m) = t']]`. -/
theorem run_verifyM_core (f : Impl PRF.sig)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen inLen outLen) f) (hL : 0 < outLen)
    (x k m t' : List Bool) (hk : k.length = keyLen) (hm : m.length = inLen)
    (ht' : t'.length ≤ outLen + 1)
    (hP : (verPrep secBits secBits' keyLen inLen outLen).run x =
      PMF.pure (encodeTuple [encodeTuple [prfPw secBits' keyLen inLen outLen, k, m], t'])) :
    (verifyM secBits secBits' keyLen inLen outLen (f.machine PRF.Alg.eval)).run x =
      ((f.machine PRF.Alg.eval).run (encodeTuple [prfPw secBits' keyLen inLen outLen, k, m])).map
        (fun w => encodeTuple [[decide (StreamCipher.dec1 w = t')]]) := by
  rw [verifyM, Carry.run_carry_tuple _ _ _ _ _ _ [t'] hP
    (by rw [length_two, length_three, verCarryBound]; omega), ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  obtain ⟨hlen, hfr⟩ := out_frame secBits' keyLen inLen outLen f hWF hL k m hk hm w hw
  rw [verPost, run_fixM_of_le _ _ ?_]
  · simp [verPostF]
  · rw [length_two, hfr, Tape.Prog.length_frame, hlen]; omega

/-- The decision of `V` from its output word. -/
theorem accepts_enc (b : Bool) : MAC.Accepts (StreamCipher.dec1 (encodeTuple [[b]])) = b := by
  rw [dec1_encodeTuple_single]; cases b <;> rfl

end Machines

/-! ### The implementation -/

section Impl

variable (secBits secBits' keyLen inLen outLen : ℕ)

/-- **The MAC `I_F` of `f` as an implementation.** -/
noncomputable def macImpl (f : Impl PRF.sig) : Impl MAC.sig where
  machine a := if a = MAC.Alg.sign then signM secBits secBits' keyLen inLen outLen
      (f.machine PRF.Alg.eval)
    else if outLen = 0 then verify0M secBits keyLen inLen
    else verifyM secBits secBits' keyLen inLen outLen (f.machine PRF.Alg.eval)
  deterministic a ha := by
    have hdF := f.deterministic PRF.Alg.eval rfl
    have hne : a ≠ MAC.Alg.sign := by
      intro h; subst h; simp [MAC.sig, MAC.Alg.sign] at ha
    simp only [hne, if_false]
    split_ifs
    · exact deterministic_fixM _ _ _
    · exact Carry.deterministic_carry _ _ _ _ (deterministic_fixM _ _ _) hdF
        (deterministic_fixM _ _ _)

theorem sign_macImpl (f : Impl PRF.sig) (k m : List Bool) (hk : k.length = keyLen)
    (hm : m.length = inLen) :
    MAC.sign (params secBits keyLen inLen) (macImpl secBits secBits' keyLen inLen outLen f) k m =
      PRF.eval (prfParams secBits' keyLen inLen outLen) f k m := by
  rw [MAC.sign, out1_eq_map _ _ (by simp [MAC.sig]), eval_eq_map]
  simp only [macImpl, if_true]
  rw [show MAC.paramsWord (params secBits keyLen inLen) = macPw secBits keyLen inLen from rfl,
    run_signM _ _ _ _ _ _ k m hk hm]

theorem verify_out (f : Impl PRF.sig) (k m t : List Bool) :
    MAC.accepts (params secBits keyLen inLen) (macImpl secBits secBits' keyLen inLen outLen f)
        k m t =
      ((macImpl secBits secBits' keyLen inLen outLen f |>.machine MAC.Alg.verify).run
        (encodeTuple [macPw secBits keyLen inLen, k, m, t])).map
          (fun w => MAC.Accepts (StreamCipher.dec1 w)) := by
  rw [MAC.accepts, MAC.verify, out1_eq_map _ _ (by simp [MAC.sig, MAC.Alg.verify, MAC.Alg.sign]),
    PMF.map_comp]
  rfl

theorem verify_macImpl (f : Impl PRF.sig)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen inLen outLen) f) (k m t : List Bool)
    (hk : k.length = keyLen) (hm : m.length = inLen) :
    MAC.accepts (params secBits keyLen inLen) (macImpl secBits secBits' keyLen inLen outLen f)
        k m t =
      (PRF.eval (prfParams secBits' keyLen inLen outLen) f k m).map fun y => decide (y = t) := by
  have hv : (MAC.Alg.verify = MAC.Alg.sign) = False := by
    simp [MAC.Alg.verify, MAC.Alg.sign]
  rw [verify_out, eval_eq_map, PMF.map_comp]
  have hlenY : ∀ w ∈ ((f.machine PRF.Alg.eval).run
      (encodeTuple [prfPw secBits' keyLen inLen outLen, k, m])).support,
      (StreamCipher.dec1 w).length = outLen := by
    intro w hw
    refine hWF k m hk hm _ ?_
    rw [eval_eq_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
  by_cases hL : outLen = 0
  · -- `m = 0`: the fixed machine deciding `t = []`.
    subst hL
    simp only [macImpl, hv, if_false, if_true]
    rw [verify0M, run_fixM, PMF.pure_map]
    have hy : ∀ w ∈ ((f.machine PRF.Alg.eval).run
        (encodeTuple [prfPw secBits' keyLen inLen 0, k, m])).support,
        (fun y => decide (y = t)) (StreamCipher.dec1 w) = decide ([] = t) := by
      intro w hw
      have := hlenY w hw
      rw [List.length_eq_zero_iff] at this
      simp [this]
    rw [Function.comp_def, map_eq_pure_of_support _ _ _ hy]
    congr 1
    simp only [cut]
    split_ifs with hx
    · rw [ver0F, decL_encodeTuple, accepts_enc]
      simp [eq_comm]
    · rw [accepts_enc]
      have : t ≠ [] := by
        intro ht; subst ht; apply hx; rw [length_four]; simp; omega
      simp [Ne.symm this]
  · have hL' : 0 < outLen := Nat.pos_of_ne_zero hL
    simp only [macImpl, hv, if_false, hL]
    by_cases ht : t.length = outLen
    · -- the regular case: `t' = t`.
      have hP : (verPrep secBits secBits' keyLen inLen outLen).run
          (encodeTuple [macPw secBits keyLen inLen, k, m, t]) =
          PMF.pure (encodeTuple [encodeTuple [prfPw secBits' keyLen inLen outLen, k, m], t]) := by
        rw [verPrep, run_fixM_of_le _ _ (by rw [length_four, verBound]; omega), verPrepF,
          decL_encodeTuple]
        simp [ht]
      rw [run_verifyM_core secBits secBits' keyLen inLen outLen f hWF hL' _ k m t hk hm
        (by omega) hP, PMF.map_comp]
      congr 1
      funext w
      simp only [Function.comp_apply, accepts_enc]
    · -- `|t| ≠ m`: `V` compares with a word of `m + 1` bits and rejects.
      have hR : (PRF.eval (prfParams secBits' keyLen inLen outLen) f k m).map
          (fun y => decide (y = t)) = PMF.pure false := by
        rw [eval_eq_map, PMF.map_comp]
        refine map_eq_pure_of_support _ _ _ (fun w hw => ?_)
        have := hlenY w hw
        simp only [Function.comp_apply, decide_eq_false_iff_not]
        intro he; rw [he] at this; exact ht this
      rw [eval_eq_map, PMF.map_comp] at hR
      rw [Function.comp_def] at hR ⊢
      rw [hR]
      -- the preparation outputs `(pwF, k', m')` with the word `0^{m+1}`
      obtain ⟨k', m', hk', hm', hP⟩ : ∃ k' m' : List Bool, k'.length = keyLen ∧
          m'.length = inLen ∧ (verPrep secBits secBits' keyLen inLen outLen).run
            (encodeTuple [macPw secBits keyLen inLen, k, m, t]) =
          PMF.pure (encodeTuple [encodeTuple [prfPw secBits' keyLen inLen outLen, k', m'],
            bad outLen]) := by
        by_cases hx : (encodeTuple [macPw secBits keyLen inLen, k, m, t]).length ≤
            verBound secBits keyLen inLen outLen
        · refine ⟨k, m, hk, hm, ?_⟩
          rw [verPrep, run_fixM_of_le _ _ hx, verPrepF, decL_encodeTuple]
          simp [ht]
        · refine ⟨List.replicate keyLen false, List.replicate inLen false, by simp, by simp, ?_⟩
          rw [verPrep, run_fixM, cut, if_neg hx]
          rfl
      rw [run_verifyM_core secBits secBits' keyLen inLen outLen f hWF hL' _ k' m' (bad outLen)
        hk' hm' (by simp [bad]) hP, PMF.map_comp]
      refine map_eq_pure_of_support _ _ _ (fun w hw => ?_)
      obtain ⟨hlen, -⟩ := out_frame secBits' keyLen inLen outLen f hWF hL' k' m' hk' hm' w hw
      simp only [Function.comp_apply, accepts_enc, decide_eq_false_iff_not]
      intro he; rw [he] at hlen; simp [bad] at hlen

/-- **The implementation has the laws of `I_F`.** -/
theorem isPRFMacImpl_macImpl (f : Impl PRF.sig)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen inLen outLen) f) :
    IsPRFMacImpl (params secBits keyLen inLen) (prfParams secBits' keyLen inLen outLen) f
      (macImpl secBits secBits' keyLen inLen outLen f) := by
  intro k hk m hm
  have hk' : k.length = keyLen := hk
  have hm' : m.length = inLen := isMsg_params.mp hm
  exact ⟨sign_macImpl secBits secBits' keyLen inLen outLen f k m hk' hm',
    fun t => verify_macImpl secBits secBits' keyLen inLen outLen f hWF k m t hk' hm'⟩

/-- The cost factor of the MAC. -/
noncomputable def macC : ℕ :=
  500000 * (signPrep secBits secBits' keyLen inLen outLen).cost +
    Carry.carryFactor (verPrep secBits secBits' keyLen inLen outLen) (verPost outLen)
      (verCarryBound secBits' keyLen inLen outLen) +
    (verify0M secBits keyLen inLen).cost

/-- **The cost of the MAC**: linear in that of `F`. -/
theorem cost_macImpl_le (f : Impl PRF.sig) :
    MAC.cost (macImpl secBits secBits' keyLen inLen outLen f) ≤
      macC secBits secBits' keyLen inLen outLen * PRF.cost f := by
  have hv : (MAC.Alg.verify = MAC.Alg.sign) = False := by
    simp [MAC.Alg.verify, MAC.Alg.sign]
  set G := f.machine PRF.Alg.eval with hG
  have e : MAC.cost (macImpl secBits secBits' keyLen inLen outLen f) =
      ((macImpl secBits secBits' keyLen inLen outLen f).machine MAC.Alg.sign).cost +
        ((macImpl secBits secBits' keyLen inLen outLen f).machine MAC.Alg.verify).cost := by
    simp only [MAC.cost, Machine.cost]; ring
  have e2 : PRF.cost f = G.cost := rfl
  have hS : ((macImpl secBits secBits' keyLen inLen outLen f).machine MAC.Alg.sign).cost ≤
      500000 * (signPrep secBits secBits' keyLen inLen outLen).cost * G.cost := by
    simp only [macImpl, if_true]
    exact Machine.cost_andThenLin_le_mul _ _
  have h1 := G.one_le_cost
  have hV : ((macImpl secBits secBits' keyLen inLen outLen f).machine MAC.Alg.verify).cost ≤
      (Carry.carryFactor (verPrep secBits secBits' keyLen inLen outLen) (verPost outLen)
        (verCarryBound secBits' keyLen inLen outLen) + (verify0M secBits keyLen inLen).cost) *
        G.cost := by
    simp only [macImpl, hv, if_false]
    split_ifs
    · calc (verify0M secBits keyLen inLen).cost ≤ (verify0M secBits keyLen inLen).cost * G.cost :=
            Nat.le_mul_of_pos_right _ h1
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · calc _ ≤ Carry.carryFactor (verPrep secBits secBits' keyLen inLen outLen) (verPost outLen)
            (verCarryBound secBits' keyLen inLen outLen) * G.cost := Carry.cost_carry_le _ _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [e, e2, macC]
  nlinarith

end Impl

end Foundations.PRFMAC
