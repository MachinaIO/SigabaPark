import Definitions.Def_Foundations_Lamport_Machines
import Definitions.Def_Foundations_MachineLoop

/-!
# Lamport's signature with one re-entered copy of the one-way function's machine

The machines of `Def_Foundations_Lamport_Machines` compute the `2v` (for `G`) and `v` (for `V`)
calls of the one-way function's machine `g` by `reps`, an unrolled chain of `Machine.andThenLin`
compositions, so their cost is bounded by `lamportC · cost(g)^{2v}`. Here the chain is replaced by
the **loop machine** of `Def_Foundations_MachineLoop` (`MLoop.loopMachine g stepM Fin N K`: one
copy of `g`'s machine re-entered in every round), with the same glue machines (`sampM`, `stepM`,
`finGM`, `prepVM`, `finVM`, `signLM`, `gen0M`, `ver0M`).

* `run_loop_st`: the loop from the state `stW aux xs []` with `|xs|` rounds ends in
  `stW aux xs (xs.map f)` (the analogue of `run_reps`), from `MLoop.run_loopMachine` with the
  indexed invariant "`i` calls made, `|xs| - i` left".
* `lamportLoopImpl g`: `G = sampM ⨟ loop(2v) ⨟ finGM`, `S = signLM`, `V = prepVM ⨟ loop(v) ⨟
  finVM` (fixed machines for `n = 0`), with `isLamportN_lamportLoopImpl`.
* **`cost_lamportLoopImpl_le`**: `Signature.cost ≤ lamportLoopC p k · IterOneWay.cost(g)^6`, the
  constant depending only on `λ, k, n, v`: the degree is **6, independent of `v`** (it was `2v`).
  The degree comes from the loop machine (`MLoop.cost_loopMachine_le_pow`): its description has
  `≈ states(g) · time(g)` control states and twice the tapes of `g`, and its clock is quadratic in
  the clocks.
-/

set_option linter.deprecated false

namespace Foundations.Lamport

open SigabaNeo Cslib Turing Glue Foundations.Iterate

section Loop

variable (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)

/-- **The chain of calls with the loop machine**: from `stW aux xs []`, `|xs|` rounds of
"`g` on the next `x`, then `stepM`", then `Fin`, is `Fin` on `stW aux xs (xs.map f)`. -/
theorem run_loop_st (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hn : 0 < p.len)
    (Fin : Machine) (aux : List Bool) (xs : List (List Bool)) (hG : Good p aux xs) :
    (MLoop.loopMachine (g.machine IterOneWay.Alg.eval) (stepM p k) Fin (stBound p k)
        xs.length).run (stW p k aux xs []) = Fin.run (stW p k aux xs (xs.map f)) := by
  set G := g.machine IterOneWay.Alg.eval
  have hys : ∀ i, ∀ y ∈ (xs.take i).map f, y.length = p.len := by
    intro i y hy
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hfl x (hG.words x (List.mem_of_mem_take hx))
  have hlen : ∀ i, i ≤ xs.length → (stW p k aux xs ((xs.take i).map f)).length ≤ stBound p k :=
    fun i hi => length_stW_le p k aux xs _ hG (by simp) (hys i)
  let Inv : ℕ → List Bool → Prop := fun j x =>
    ∃ i, i + j = xs.length ∧ x = stW p k aux xs ((xs.take i).map f)
  have hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun w => (stepM p k).run (MultiTapeTM.frame w ++ rest)) =
        (block p k G).run x := by
    rintro j x ⟨i, hij, rfl⟩
    have hl := hlen i (by omega)
    rw [stW] at hl ⊢
    refine ⟨_, _, Tape.Prog.encodeTuple_cons _ _, ?_⟩
    rw [run_block p k G _ _ hl]
    rfl
  have hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ ((block p k G).run x).support, Inv j y := by
    rintro j x ⟨i, hij, rfl⟩ y hy
    rw [run_block_st p k g f hf hfl hn aux xs hG i (by omega), PMF.support_pure,
      Set.mem_singleton_iff] at hy
    exact ⟨i + 1, by omega, hy⟩
  have hk : ∀ j i, i + j = xs.length →
      kpow (block p k G).run j (stW p k aux xs ((xs.take i).map f)) =
        PMF.pure (stW p k aux xs (xs.map f)) := by
    intro j
    induction j with
    | zero => intro i hi; rw [kpow, show i = xs.length by omega, List.take_length]
    | succ j ih =>
      intro i hi
      show ((block p k G).run _).bind _ = _
      rw [run_block_st p k g f hf hfl hn aux xs hG i (by omega), PMF.pure_bind]
      exact ih (i + 1) (by omega)
  have h0 : stW p k aux xs [] = stW p k aux xs ((xs.take 0).map f) := by simp
  rw [h0, MLoop.run_loopMachine (block p k G).run Inv hround hinv (stBound p k) xs.length _
    ⟨0, by omega, rfl⟩ (hlen 0 (by omega)), hk xs.length 0 (by omega), PMF.pure_bind]

/-- **`G` with the loop** (`n ≥ 1`): the sampling, the loop of `2v` calls, the output. -/
noncomputable def genL (G : Machine) : Machine :=
  (sampM p k).andThenLin
    (MLoop.loopMachine G (stepM p k) (finGM p k) (stBound p k) (2 * p.msgLen))

/-- **`V` with the loop** (`n ≥ 1`): the preparation, the loop of `v` calls, the decision. -/
noncomputable def verL (G : Machine) : Machine :=
  (prepVM p k).andThenLin
    (MLoop.loopMachine G (stepM p k) (finVM p k) (stBound p k) p.msgLen)

/-- **Lamport's scheme over `g`, with the loop machine.** -/
noncomputable def lamportLoopImpl (g : Impl IterOneWay.sig) : Impl Signature.sig where
  machine a :=
    if a = Signature.Alg.keyGen then
      (if p.len = 0 then gen0M p else genL p k (g.machine IterOneWay.Alg.eval))
    else if a = Signature.Alg.sign then signLM p
    else (if p.len = 0 then ver0M p else verL p k (g.machine IterOneWay.Alg.eval))
  deterministic a ha := by
    have hdG := g.deterministic IterOneWay.Alg.eval rfl
    have h1 : a ≠ Signature.Alg.keyGen := by
      intro h; subst h; simp [Signature.sig, Signature.Alg.keyGen] at ha
    have h2 : a ≠ Signature.Alg.sign := by
      intro h; subst h; simp [Signature.sig, Signature.Alg.sign, Signature.Alg.keyGen] at ha
    simp only [h1, h2, if_false]
    split_ifs
    · exact deterministic_fixM _ _ _
    · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
        (MLoop.deterministic_loopMachine _ _ _ hdG (deterministic_fixM _ _ _)
          (deterministic_fixM _ _ _) _ _)

/-- **The law of `G`.** -/
theorem keyGen_lamportLoopImpl (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) :
    Signature.keyGen (sigParams p) (lamportLoopImpl p k g) =
      (uniformWords p.len (2 * p.msgLen)).map
        (fun xs => (encodeTuple (xs.map f), encodeTuple xs)) := by
  unfold Signature.keyGen
  rw [out2_eq_map _ _ (by simp [Signature.sig])]
  simp only [lamportLoopImpl, if_true]
  by_cases h0 : p.len = 0
  · have hf0 : f [] = [] := List.length_eq_zero_iff.mp (by rw [hfl [] (by simp [h0]), h0])
    simp only [h0, if_true]
    rw [gen0M, run_fixM, PMF.pure_map, uniformWords_zero, PMF.pure_map, List.map_replicate,
      hf0]
    simp [cut, gen0W, decodeTuple_two]
  · have hn : 0 < p.len := Nat.pos_of_ne_zero h0
    simp only [h0, if_false]
    rw [genL, Machine.run_andThenLin, sampM, run_randM _ _ (by rw [Tape.Prog.encodeTuple_single, Tape.Prog.length_frame]; exact le_rfl),
      show (fun w => sampF p k (encodeTuple [Signature.paramsWord (sigParams p)]) w) =
        (fun xs => stW p k [] xs []) ∘ chunks p.len (2 * p.msgLen) from rfl,
      ← PMF.map_comp, uniformList_chunks, PMF.bind_map]
    have hrun : ∀ xs ∈ (uniformWords p.len (2 * p.msgLen)).support,
        ((MLoop.loopMachine (g.machine IterOneWay.Alg.eval) (stepM p k) (finGM p k) (stBound p k)
            (2 * p.msgLen)).run ∘ (fun xs => stW p k [] xs [])) xs =
        PMF.pure (encodeTuple [encodeTuple (xs.map f), encodeTuple xs]) := by
      intro xs hxs
      obtain ⟨hlen, hw⟩ := mem_support_uniformWords hxs
      have hG : Good p [] xs := ⟨by omega, hw, by simp⟩
      have hr := run_loop_st p k g f hf hfl hn (finGM p k) [] xs hG
      rw [hlen] at hr
      have hys : ∀ y ∈ xs.map f, y.length = p.len := by
        intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hfl x (hw x hx)
      rw [Function.comp_apply, hr, finGM, run_fixM_of_le _ _
        (length_stW_le p k [] xs _ hG (by simp) hys)]
      simp [finGF, stW]
    rw [Probability.PMF.bind_congr_on_support _ _ _ hrun, PMF.map_bind]
    simp only [PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext xs
    simp [decodeTuple_two]

/-- **The law of `S`.** -/
theorem sign_lamportLoopImpl (xs : List (List Bool)) (hxs : xs.length = 2 * p.msgLen)
    (hw : ∀ x ∈ xs, x.length = p.len) (m : List Bool) (hm : m.length = p.msgLen) :
    Signature.sign (sigParams p) (lamportLoopImpl p k g) (encodeTuple xs) m =
      PMF.pure (encodeTuple (selectKeys xs m)) := by
  unfold Signature.sign
  rw [out1_eq_map _ _ (by simp [Signature.sig, Signature.Alg.sign, Signature.Alg.keyGen])]
  simp only [lamportLoopImpl, sign_ne_keyGen, if_false, if_true]
  have hl := length_encodeTuple_eq xs p.len hw
  rw [signLM, run_fixM_of_le _ _ (by rw [PRFMAC.length_three, hl, hxs, hm, signBound, sigPw]),
    PMF.pure_map]
  simp [signF, PRFMAC.dec1_encodeTuple_single]

/-- **The run of `V` with the loop** (`n ≥ 1`) on public keys of `2v` words of `n` bits. -/
theorem run_verL (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hn : 0 < p.len)
    (ys : List (List Bool)) (hys : ys.length = 2 * p.msgLen) (hy : ∀ y ∈ ys, y.length = p.len)
    (m σ : List Bool) (hm : m.length = p.msgLen) :
    (verL p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
      PMF.pure (encodeTuple [verifyOut p.len f ys m σ]) := by
  have hT := targets_words p ys hys hy m
  have hTl := length_encodeTuple_eq _ p.len hT
  rw [length_targets] at hTl
  have haux : ∀ (b : Bool) (T : List (List Bool)), (∀ t ∈ T, t.length = p.len) →
      T.length ≤ p.msgLen → (auxV b T).length ≤ auxBound p := by
    intro b T hT' hTl'
    have h1 := length_encodeTuple_eq _ p.len hT'
    have h2 : T.length * (2 * p.len + 1) ≤ p.msgLen * (2 * p.len + 1) :=
      Nat.mul_le_mul_right _ hTl'
    rw [auxV, PRFMAC.length_two, h1, auxBound]
    simp only [List.length_singleton]
    nlinarith
  have hfin : ∀ (aux : List Bool) (xs : List (List Bool)), Good p aux xs →
      (verL p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
        (MLoop.loopMachine (g.machine IterOneWay.Alg.eval) (stepM p k) (finVM p k) (stBound p k)
          p.msgLen).run (stW p k aux xs []) →
      xs.length = p.msgLen →
      (verL p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
        PMF.pure (finVF (stW p k aux xs (xs.map f))) := by
    intro aux xs hG he hxl
    have hr := run_loop_st p k g f hf hfl hn (finVM p k) aux xs hG
    rw [hxl] at hr
    have hys' : ∀ y ∈ xs.map f, y.length = p.len := by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact hfl x (hG.words x hx)
    rw [he, hr, finVM, run_fixM_of_le _ _ (length_stW_le p k aux xs _ hG (by simp) hys')]
  by_cases hv : ValidSig p σ
  · obtain ⟨ss, hd, hw⟩ := hv
    have hsl := decodeArgs_length hd
    have hx : (encodeTuple [sigPw p, encodeTuple ys, m, σ]).length ≤ prepVBound p := by
      rw [← decodeArgs_spec hd, PRFMAC.length_four, length_encodeTuple_eq ys p.len hy,
        length_encodeTuple_eq ss p.len hw, hsl, hys, hm, prepVBound]
    have hG : Good p (auxV true (targets p ys m)) ss :=
      ⟨by omega, hw, haux true _ hT (by rw [length_targets])⟩
    rw [hfin _ ss hG ?_ hsl]
    · congr 1
      by_cases hmap : ss.map f = targets p ys m
      · rw [verifyOut_eq_true _ _ _ _ _ ((accepts_iff p p.len f ys m σ hm).mpr ⟨ss, hd, hw, hmap⟩)]
        simp [finVF, stW, auxV, hmap]
      · rw [verifyOut_eq_false _ _ _ _ _ (fun hA => by
          obtain ⟨ss', hd', -, hmap'⟩ := (accepts_iff p p.len f ys m σ hm).mp hA
          rw [hd] at hd'; cases hd'; exact hmap hmap')]
        simp [finVF, stW, auxV, hmap]
    · rw [verL, Machine.run_andThenLin, prepVM, run_fixM_of_le _ _ hx, PMF.pure_bind]
      congr 1
      simp only [prepVF]
      split_ifs with hc
      · simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, hd]
        rfl
      · exfalso; apply hc
        simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
        exact ⟨ss, hd, hw⟩
  · have hnA : ¬ Accepts p.len f ys m σ := fun hA => by
      obtain ⟨ss, hd, hw, -⟩ := (accepts_iff p p.len f ys m σ hm).mp hA
      exact hv ⟨ss, hd, hw⟩
    obtain ⟨T, hT', hTl', hP⟩ : ∃ T : List (List Bool), (∀ t ∈ T, t.length = p.len) ∧
        T.length ≤ p.msgLen ∧ (prepVM p k).run (encodeTuple [sigPw p, encodeTuple ys, m, σ]) =
          PMF.pure (stW p k (auxV false T) (dummy p) []) := by
      by_cases hx : (encodeTuple [sigPw p, encodeTuple ys, m, σ]).length ≤ prepVBound p
      · refine ⟨targets p ys m, hT, by rw [length_targets], ?_⟩
        rw [prepVM, run_fixM_of_le _ _ hx]
        congr 1
        simp only [prepVF]
        split_ifs with hc
        · exfalso
          simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ] at hc
          exact hv hc
        · simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
      · refine ⟨[], by simp, by simp, ?_⟩
        rw [prepVM, run_fixM, cut, if_neg hx]
    have hG : Good p (auxV false T) (dummy p) :=
      ⟨by simp only [dummy, List.length_replicate]; omega, by simp [dummy], haux false T hT' hTl'⟩
    rw [hfin _ _ hG (by rw [verL, Machine.run_andThenLin, hP, PMF.pure_bind]) (by simp [dummy]),
      verifyOut_eq_false _ _ _ _ _ hnA]
    simp [finVF, stW, auxV]

/-- **The law of `V`.** -/
theorem verify_lamportLoopImpl (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len)
    (ys : List (List Bool)) (hys : ys.length = 2 * p.msgLen) (hy : ∀ y ∈ ys, y.length = p.len)
    (m σ : List Bool) (hm : m.length = p.msgLen) :
    Signature.verify (sigParams p) (lamportLoopImpl p k g) (encodeTuple ys) m σ =
      PMF.pure (verifyOut p.len f ys m σ) := by
  unfold Signature.verify
  rw [out1_eq_map _ _ (by simp [Signature.sig, Signature.Alg.verify, Signature.Alg.sign,
    Signature.Alg.keyGen])]
  simp only [lamportLoopImpl, verify_ne_keyGen, verify_ne_sign, if_false]
  have e : Signature.paramsWord (sigParams p) = sigPw p := rfl
  rw [e]
  split_ifs with h0
  · rw [run_ver0M p f hfl h0 ys hys hy m σ hm, PMF.pure_map, PRFMAC.dec1_encodeTuple_single]
  · rw [run_verL p k g f hf hfl (Nat.pos_of_ne_zero h0) ys hys hy m σ hm, PMF.pure_map,
      PRFMAC.dec1_encodeTuple_single]

/-- **The implementation with the loop has the corrected Lamport laws.** -/
theorem isLamportN_lamportLoopImpl (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) :
    IsLamportN p f (lamportLoopImpl p k g) := by
  refine ⟨keyGen_lamportLoopImpl p k g f hf hfl, fun xs hxs hw m hm => ?_,
    fun xs hxs hw m σ hm => ?_⟩
  · exact sign_lamportLoopImpl p k g xs hxs hw m hm
  · refine verify_lamportLoopImpl p k g f hf hfl _ (by simp [hxs]) (fun y hy => ?_) m σ hm
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hfl x (hw x hx)

end Loop

/-! ### Cost -/

section LoopCost

variable (p : Params) (k : ℕ)

/-- **The cost constant of the implementation with the loop**: depends only on `λ, k, n, v`. -/
noncomputable def lamportLoopC : ℕ :=
  500000 * (sampM p k).cost * MLoop.loopC (stepM p k) (finGM p k) (stBound p k) (2 * p.msgLen) +
    500000 * (prepVM p k).cost * MLoop.loopC (stepM p k) (finVM p k) (stBound p k) p.msgLen +
    (signLM p).cost + (gen0M p).cost + (ver0M p).cost

/-- **The cost of Lamport's scheme with the loop**: `lamportLoopC · cost(g)^6`, the degree
independent of `v`. -/
theorem cost_lamportLoopImpl_le (g : Impl IterOneWay.sig) :
    Signature.cost (lamportLoopImpl p k g) ≤ lamportLoopC p k * IterOneWay.cost g ^ 6 := by
  set G := g.machine IterOneWay.Alg.eval with hG
  have ec : IterOneWay.cost g = G.cost := rfl
  rw [ec]
  set c := G.cost with hc
  have hc1 : 1 ≤ c := G.one_le_cost
  set X := c ^ 6 with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hc1
  set A1 := 500000 * (sampM p k).cost *
    MLoop.loopC (stepM p k) (finGM p k) (stBound p k) (2 * p.msgLen)
  set A2 := 500000 * (prepVM p k).cost * MLoop.loopC (stepM p k) (finVM p k) (stBound p k) p.msgLen
  set A3 := (signLM p).cost
  set A4 := (gen0M p).cost
  set A5 := (ver0M p).cost
  have e : Signature.cost (lamportLoopImpl p k g) =
      ((lamportLoopImpl p k g).machine Signature.Alg.keyGen).cost +
        ((lamportLoopImpl p k g).machine Signature.Alg.sign).cost +
        ((lamportLoopImpl p k g).machine Signature.Alg.verify).cost := by
    simp only [Signature.cost, Machine.cost]; ring
  have hGen : ((lamportLoopImpl p k g).machine Signature.Alg.keyGen).cost ≤ (A1 + A4) * X := by
    simp only [lamportLoopImpl, if_true]
    split_ifs
    · calc (gen0M p).cost ≤ A4 * X := Nat.le_mul_of_pos_right _ hX1
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have h1 := Machine.cost_andThenLin_le_mul (sampM p k)
        (MLoop.loopMachine G (stepM p k) (finGM p k) (stBound p k) (2 * p.msgLen))
      have h2 := MLoop.cost_loopMachine_le_pow G (stepM p k) (finGM p k) (stBound p k)
        (2 * p.msgLen)
      calc (genL p k G).cost ≤ 500000 * (sampM p k).cost *
            (MLoop.loopMachine G (stepM p k) (finGM p k) (stBound p k) (2 * p.msgLen)).cost := h1
        _ ≤ 500000 * (sampM p k).cost *
            (MLoop.loopC (stepM p k) (finGM p k) (stBound p k) (2 * p.msgLen) * c ^ 6) := by
          gcongr
        _ = A1 * X := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hSig : ((lamportLoopImpl p k g).machine Signature.Alg.sign).cost ≤ A3 * X := by
    simp only [lamportLoopImpl, sign_ne_keyGen, if_false, if_true]
    exact Nat.le_mul_of_pos_right _ hX1
  have hVer : ((lamportLoopImpl p k g).machine Signature.Alg.verify).cost ≤ (A2 + A5) * X := by
    simp only [lamportLoopImpl, verify_ne_keyGen, verify_ne_sign, if_false]
    split_ifs
    · calc (ver0M p).cost ≤ A5 * X := Nat.le_mul_of_pos_right _ hX1
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have h1 := Machine.cost_andThenLin_le_mul (prepVM p k)
        (MLoop.loopMachine G (stepM p k) (finVM p k) (stBound p k) p.msgLen)
      have h2 := MLoop.cost_loopMachine_le_pow G (stepM p k) (finVM p k) (stBound p k) p.msgLen
      calc (verL p k G).cost ≤ 500000 * (prepVM p k).cost *
            (MLoop.loopMachine G (stepM p k) (finVM p k) (stBound p k) p.msgLen).cost := h1
        _ ≤ 500000 * (prepVM p k).cost *
            (MLoop.loopC (stepM p k) (finVM p k) (stBound p k) p.msgLen * c ^ 6) := by gcongr
        _ = A2 * X := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hsum : (A1 + A4) * X + A3 * X + (A2 + A5) * X = lamportLoopC p k * X := by
    simp only [lamportLoopC, A1, A2, A3, A4, A5]; ring
  rw [e]
  omega

end LoopCost

end Foundations.Lamport
