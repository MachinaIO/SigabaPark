import Definitions.Def_Foundations_Winternitz_Chain

/-!
# The Winternitz scheme as explicit machines with cost `C · cost(f)^6`

Boneh–Shoup (v0.6), Section 14.3 (p. 591, the algorithms `G`, `S`, `V` of `S_win`). For any
implementation `g` of `Foundations.IterOneWay` computing a length-preserving `f` on `{0,1}^n`
(`n ≥ 1`) and any `P` into `I_d^N`, `winternitzImpl p k P g` implements the signature algorithms
with the laws `IsWinternitzN` (`Def_Foundations_Impl_Winternitz`), each algorithm being a fixed
preparation machine followed by the chain loop of `Def_Foundations_Winternitz_Chain`
(`N d` rounds re-entering `g`'s machine) and a fixed final machine:

* `G = sampM ⨟ loop(finGM)`: `sampM` draws `N n` fair coins cut into `xs`
  (`Lamport.uniformList_chunks`), the counts are all `d`; `finGM` outputs
  `⟨⟨xs.map f^{(d)}⟩, ⟨xs⟩⟩`.
* `S = prepSM ⨟ loop(finSM)`: `prepSM` decodes `sk = ⟨xs⟩` and sets the counts `P(m)`; `finSM`
  outputs `⟨sigVals f xs (P m)⟩`.
* `V = prepVM ⨟ loop(finVM)`: `prepVM` decodes `σ` into `N` words of `n` bits (or flags it
  invalid, also when the input is too long for its table: then `σ` cannot be valid) and sets the
  counts `d − P(m)ᵢ`; `finVM` accepts iff `σ` was valid and the chain tops equal `pk`
  (`accepts_iff`).

**Main results.** `isWinternitzN_impl` and `cost_winternitzImpl_le`:
`Signature.cost ≤ winternitzC p k P · IterOneWay.cost(g)^6`, the constant depending only on
`λ, k, n, d, v, N` and `P` (the degree `6` comes from `MLoop.cost_loopMachine_le_pow`).
-/

set_option linter.deprecated false

namespace Foundations.Winternitz

open SigabaNeo Cslib Turing Glue Foundations.Iterate

section Machines

variable (p : Params) (k : ℕ) (P : List Bool → List ℕ)

/-! ### `G` -/

/-- The sampling: `N n` fair coins cut into `xs`, the initial state with counts `d`. -/
def sampF (_ w : List Bool) : List Bool :=
  stW p k (encodeTuple (Lamport.chunks p.len p.chains w)) (List.replicate p.chains p.iters) 0
    (Lamport.chunks p.len p.chains w)

/-- The fixed randomized machine of the sampling. -/
noncomputable def sampM : Machine :=
  randM (2 * (sigPw p).length + 1) (p.chains * p.len) (sampF p k) []

/-- The output of `G` from the final state: `⟨⟨vals⟩, aux⟩` (`aux = ⟨xs⟩`). -/
noncomputable def finGF (y : List Bool) : List Bool :=
  encodeTuple [encodeTuple (decL ((decL ((decL y).getD 1 [])).getD 3 [])),
    (decL ((decL y).getD 1 [])).getD 0 []]

/-- The fixed machine of the output of `G`. -/
noncomputable def finGM : Machine := fixM (stBound p k) finGF []

/-- **The machine of `G`.** -/
noncomputable def genL (G : Machine) : Machine :=
  (sampM p k).andThenLin
    (MLoop.loopMachine G (stepM p k) (finGM p k) (stBound p k) (p.chains * p.iters))

/-! ### `S` -/

/-- The bound on the honest inputs of `S`. -/
def signBound : ℕ := 2 * (sigPw p).length + 2 * wordsLen p + 2 * p.msgLen + 3

/-- The preparation of `S`: from `⟨pw, ⟨xs⟩, m⟩` the state with the values `xs` and the counts
`P(m)`. -/
noncomputable def prepSF (x : List Bool) : List Bool :=
  stW p k [] (P ((decL x).getD 2 [])) 0 (decL ((decL x).getD 1 []))

/-- The fixed machine of the preparation of `S`. -/
noncomputable def prepSM : Machine := fixM (signBound p) (prepSF p k P) []

/-- The output of `S` from the final state: `⟨⟨vals⟩⟩`. -/
noncomputable def finSF (y : List Bool) : List Bool :=
  encodeTuple [encodeTuple (decL ((decL ((decL y).getD 1 [])).getD 3 []))]

/-- The fixed machine of the output of `S`. -/
noncomputable def finSM : Machine := fixM (stBound p k) finSF []

/-- **The machine of `S`.** -/
noncomputable def signL (G : Machine) : Machine :=
  (prepSM p k P).andThenLin
    (MLoop.loopMachine G (stepM p k) (finSM p k) (stBound p k) (p.chains * p.iters))

/-! ### `V` -/

/-- `σ` encodes `N` words of `n` bits. -/
def ValidSig (σ : List Bool) : Prop :=
  ∃ ss : List (List Bool), decodeArgs p.chains σ = some ss ∧ ∀ s ∈ ss, s.length = p.len

/-- The placeholder values of an invalid signature. -/
def dummy : List (List Bool) := List.replicate p.chains (List.replicate p.len false)

/-- The counts of `V`: `d − P(m)ᵢ`. -/
def vCounts (m : List Bool) : List ℕ := (P m).map (p.iters - ·)

open Classical in
/-- The preparation of `V`: from `⟨pw, pk, m, σ⟩` the state with `aux = ⟨[valid], pk⟩`, the
values of `σ` (placeholders if invalid) and the counts `d − P(m)ᵢ`. -/
noncomputable def prepVF (x : List Bool) : List Bool :=
  if h : ValidSig p ((decL x).getD 3 []) then
    stW p k (encodeTuple [[true], (decL x).getD 1 []]) (vCounts p P ((decL x).getD 2 [])) 0
      (Classical.choose h)
  else
    stW p k (encodeTuple [[false], (decL x).getD 1 []]) (vCounts p P ((decL x).getD 2 [])) 0
      (dummy p)

/-- The rejecting state (the preparation's output on inputs too long for its table). -/
def rejW : List Bool :=
  stW p k (encodeTuple [[false], []]) (List.replicate p.chains 0) 0 (dummy p)

/-- The fixed machine of the preparation of `V`. -/
noncomputable def prepVM : Machine := fixM (prepVBound p) (prepVF p k P) (rejW p k)

open Classical in
/-- The decision of `V` from the final state: accept iff the flag is set and the values equal
`pk`'s entries. -/
noncomputable def finVF (y : List Bool) : List Bool :=
  if (decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 0 [] = [true] ∧
      decL ((decL ((decL y).getD 1 [])).getD 3 []) =
        decL ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 1 [])
  then encodeTuple [[true]] else encodeTuple [[false]]

/-- The fixed machine of the decision of `V`. -/
noncomputable def finVM : Machine := fixM (stBound p k) finVF []

/-- **The machine of `V`.** -/
noncomputable def verL (G : Machine) : Machine :=
  (prepVM p k P).andThenLin
    (MLoop.loopMachine G (stepM p k) (finVM p k) (stBound p k) (p.chains * p.iters))

/-! ### The implementation -/

/-- **The Winternitz scheme over `g`.** -/
noncomputable def winternitzImpl (g : Impl IterOneWay.sig) : Impl Signature.sig where
  machine a :=
    if a = Signature.Alg.keyGen then genL p k (g.machine IterOneWay.Alg.eval)
    else if a = Signature.Alg.sign then signL p k P (g.machine IterOneWay.Alg.eval)
    else verL p k P (g.machine IterOneWay.Alg.eval)
  deterministic a ha := by
    have hdG := g.deterministic IterOneWay.Alg.eval rfl
    have h1 : a ≠ Signature.Alg.keyGen := by
      intro h; subst h; simp [Signature.sig, Signature.Alg.keyGen] at ha
    have h2 : a ≠ Signature.Alg.sign := by
      intro h; subst h; simp [Signature.sig, Signature.Alg.sign, Signature.Alg.keyGen] at ha
    simp only [h1, h2, if_false]
    exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
      (MLoop.deterministic_loopMachine _ _ _ hdG (deterministic_fixM _ _ _)
        (deterministic_fixM _ _ _) _ _)

variable (g : Impl IterOneWay.sig) (f : List Bool → List Bool)

theorem sigVals_replicate (xs : List (List Bool)) (hxs : xs.length = p.chains) :
    sigVals f xs (List.replicate p.chains p.iters) = xs.map f^[p.iters] := by
  refine List.ext_getElem (by simp [length_sigVals, hxs]) fun q h1 h2 => ?_
  have hq : q < p.chains := by rwa [length_sigVals, List.length_replicate] at h1
  have e := getD_sigVals f xs (s := List.replicate p.chains p.iters) (i := q) (by simpa using hq)
  rw [List.getD_eq_getElem _ _ h1] at e
  rw [e, List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hq),
    List.getD_eq_getElem _ _ (by omega)]
  simp

theorem words_sigVals (hfl : LenPres p.len f) (xs : List (List Bool))
    (hxs : xs.length = p.chains) (hw : ∀ x ∈ xs, x.length = p.len) (cs : List ℕ)
    (hcs : cs.length = p.chains) : ∀ y ∈ sigVals f xs cs, y.length = p.len := by
  intro y hy
  unfold sigVals at hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  refine iterate_len hfl _ _ ?_
  have h : q < xs.length := by omega
  rw [List.getD_eq_getElem _ _ h]; exact hw _ (List.getElem_mem h)

theorem le_of_mem_P (hR : IntoRange p.msgLen p.iters p.chains P) {m : List Bool}
    (hm : m.length = p.msgLen) {c : ℕ} (hc : c ∈ P m) : c ≤ p.iters := by
  obtain ⟨hPl, hPd⟩ := hR m hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have := hPd i (hPl ▸ hi)
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem length_vCounts (m : List Bool) : (vCounts p P m).length = (P m).length := by
  simp [vCounts]

theorem getD_vCounts (m : List Bool) {q : ℕ} (hq : q < (P m).length) :
    (vCounts p P m).getD q 0 = p.iters - (P m).getD q 0 := by
  unfold vCounts
  rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map,
    List.getD_eq_getElem _ _ hq]

theorem vCounts_le (m : List Bool) : ∀ c ∈ vCounts p P m, c ≤ p.iters := by
  intro c hc
  simp only [vCounts, List.mem_map] at hc
  obtain ⟨a, -, rfl⟩ := hc
  omega

/-- **The law of `G`.** -/
theorem keyGen_impl (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) :
    Signature.keyGen (sigParams p) (winternitzImpl p k P g) =
      (Lamport.uniformWords p.len p.chains).map
        (fun xs => (encodeTuple (xs.map f^[p.iters]), encodeTuple xs)) := by
  unfold Signature.keyGen
  rw [Lamport.out2_eq_map _ _ (by simp [Signature.sig])]
  simp only [winternitzImpl, if_true]
  rw [genL, Machine.run_andThenLin, sampM, run_randM _ _ (by
      rw [Tape.Prog.encodeTuple_single, Tape.Prog.length_frame]; exact le_rfl),
    show (fun w => sampF p k (encodeTuple [Signature.paramsWord (sigParams p)]) w) =
      (fun xs => stW p k (encodeTuple xs) (List.replicate p.chains p.iters) 0 xs) ∘
        Lamport.chunks p.len p.chains from rfl,
    ← PMF.map_comp, Lamport.uniformList_chunks, PMF.bind_map]
  have hrun : ∀ xs ∈ (Lamport.uniformWords p.len p.chains).support,
      ((MLoop.loopMachine (g.machine IterOneWay.Alg.eval) (stepM p k) (finGM p k) (stBound p k)
          (p.chains * p.iters)).run ∘
        (fun xs => stW p k (encodeTuple xs) (List.replicate p.chains p.iters) 0 xs)) xs =
      PMF.pure (encodeTuple [encodeTuple (xs.map f^[p.iters]), encodeTuple xs]) := by
    intro xs hxs
    obtain ⟨hlen, hw⟩ := Lamport.mem_support_uniformWords hxs
    have hG : Good p (encodeTuple xs) (List.replicate p.chains p.iters) xs :=
      ⟨by rw [length_encodeTuple_eq xs p.len hw, hlen]; unfold auxBound wordsLen; omega,
        by simp, by simp, hlen, hw⟩
    have hr := run_loop_st p k f g hf hfl hn (finGM p k) _ _ xs hG
    rw [sigVals_replicate p f xs hlen] at hr
    have hys : ∀ y ∈ xs.map f^[p.iters], y.length = p.len := by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact iterate_len hfl _ x (hw x hx)
    rw [Function.comp_apply, hr, finGM, run_fixM_of_le _ _
      (length_stW_le p k _ _ xs _ _ hG le_rfl (by simp [hlen]) hys)]
    simp [finGF, stW]
  rw [Probability.PMF.bind_congr_on_support _ _ _ hrun, PMF.map_bind]
  simp only [PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext xs
  simp [Lamport.decodeTuple_two]

/-- **The law of `S`.** -/
theorem sign_impl (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) (hR : IntoRange p.msgLen p.iters p.chains P) (xs : List (List Bool))
    (hxs : xs.length = p.chains) (hw : ∀ x ∈ xs, x.length = p.len) (m : List Bool)
    (hm : m.length = p.msgLen) :
    Signature.sign (sigParams p) (winternitzImpl p k P g) (encodeTuple xs) m =
      PMF.pure (encodeTuple (sigVals f xs (P m))) := by
  unfold Signature.sign
  rw [out1_eq_map _ _ (by simp [Signature.sig, Signature.Alg.sign, Signature.Alg.keyGen])]
  simp only [winternitzImpl, Lamport.sign_ne_keyGen, if_false, if_true]
  have hl := length_encodeTuple_eq xs p.len hw
  obtain ⟨hPl, -⟩ := hR m hm
  have hG : Good p [] (P m) xs :=
    ⟨by simp, hPl, fun c hc => le_of_mem_P p P hR hm hc, hxs, hw⟩
  rw [signL, Machine.run_andThenLin, prepSM, run_fixM_of_le _ _ (by
      rw [PRFMAC.length_three, hl, hxs, hm, signBound, sigPw, wordsLen]), PMF.pure_bind]
  simp only [prepSF, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
  rw [run_loop_st p k f g hf hfl hn (finSM p k) [] (P m) xs hG, finSM,
    run_fixM_of_le _ _ (length_stW_le p k [] (P m) xs _ _ hG le_rfl
      (by rw [length_sigVals, hPl]) (words_sigVals p f hfl xs hxs hw _ hPl)), PMF.pure_map]
  simp [finSF, stW, PRFMAC.dec1_encodeTuple_single]

/-- `V`'s test through the chain values: `σ` decodes into `N` words of `n` bits whose chains of
`d − P(m)ᵢ` steps end in `pk`. -/
theorem accepts_iff (hR : IntoRange p.msgLen p.iters p.chains P) (ys : List (List Bool))
    (hys : ys.length = p.chains) (m σ : List Bool) (hm : m.length = p.msgLen) :
    Accepts p f P ys m σ ↔ ∃ ss : List (List Bool), decodeArgs p.chains σ = some ss ∧
      (∀ s ∈ ss, s.length = p.len) ∧ sigVals f ss (vCounts p P m) = ys := by
  obtain ⟨hPl, -⟩ := hR m hm
  constructor
  · rintro ⟨ss, hd, hall⟩
    have hsl := Lamport.decodeArgs_length hd
    refine ⟨ss, hd, fun s hs => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      have := (hall i (hsl ▸ hi)).1
      rwa [List.getD_eq_getElem _ _ hi] at this
    · refine List.ext_getElem (by rw [length_sigVals, length_vCounts, hPl, hys]) fun q h1 h2 => ?_
      have hq : q < p.chains := by rwa [length_sigVals, length_vCounts, hPl] at h1
      rw [← List.getD_eq_getElem _ ([] : List Bool) h1, ← List.getD_eq_getElem _ ([] : List Bool) h2,
        getD_sigVals f ss (by rw [length_vCounts, hPl]; exact hq),
        getD_vCounts p P m (by rw [hPl]; exact hq)]
      exact (hall q hq).2
  · rintro ⟨ss, hd, hw, heq⟩
    have hsl := Lamport.decodeArgs_length hd
    refine ⟨ss, hd, fun i hi => ⟨?_, ?_⟩⟩
    · rw [List.getD_eq_getElem _ _ (hsl ▸ hi)]; exact hw _ (List.getElem_mem _)
    · have e := getD_sigVals f ss (s := vCounts p P m) (i := i) (by rw [length_vCounts, hPl]; exact hi)
      rw [getD_vCounts p P m (by rw [hPl]; exact hi), heq] at e
      exact e.symm

theorem validSig_of_accepts {ys : List (List Bool)} {m σ : List Bool}
    (h : Accepts p f P ys m σ) : ValidSig p σ := by
  obtain ⟨ss, hd, hall⟩ := h
  have hsl := Lamport.decodeArgs_length hd
  refine ⟨ss, hd, fun s hs => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have := (hall i (hsl ▸ hi)).1
  rwa [List.getD_eq_getElem _ _ hi] at this

open Classical in
theorem prepVF_eq (pw pk m σ : List Bool) :
    prepVF p k P (encodeTuple [pw, pk, m, σ]) =
      if h : ValidSig p σ then
        stW p k (encodeTuple [[true], pk]) (vCounts p P m) 0 (Classical.choose h)
      else stW p k (encodeTuple [[false], pk]) (vCounts p P m) 0 (dummy p) := by
  unfold prepVF
  rw [decL_encodeTuple]
  rfl

/-- **The run of `V`** on the honest public keys. -/
theorem run_verL (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) (hR : IntoRange p.msgLen p.iters p.chains P) (xs : List (List Bool))
    (hxs : xs.length = p.chains) (hw : ∀ x ∈ xs, x.length = p.len) (m σ : List Bool)
    (hm : m.length = p.msgLen) :
    (verL p k P (g.machine IterOneWay.Alg.eval)).run
        (encodeTuple [Signature.paramsWord (sigParams p), encodeTuple (xs.map f^[p.iters]), m, σ]) =
      PMF.pure (encodeTuple [verifyOut p f P (xs.map f^[p.iters]) m σ]) := by
  set ys := xs.map f^[p.iters] with hysd
  set x := encodeTuple [Signature.paramsWord (sigParams p), encodeTuple ys, m, σ] with hxd
  have hysl : ys.length = p.chains := by simp [ys, hxs]
  have hyw : ∀ y ∈ ys, y.length = p.len := by
    intro y hy; simp only [ys, List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
    exact iterate_len hfl _ x (hw x hx)
  have hpk := length_encodeTuple_eq ys p.len hyw
  obtain ⟨hPl, -⟩ := hR m hm
  have hcsl : (vCounts p P m).length = p.chains := by rw [length_vCounts, hPl]
  have hfin : ∀ (b : Bool) (pk : List Bool) (cs : List ℕ) (ss : List (List Bool)),
      Good p (encodeTuple [[b], pk]) cs ss →
      (prepVM p k P).run x = PMF.pure (stW p k (encodeTuple [[b], pk]) cs 0 ss) →
      (verL p k P (g.machine IterOneWay.Alg.eval)).run x =
        PMF.pure (if b = true ∧ sigVals f ss cs = decL pk then encodeTuple [[true]]
          else encodeTuple [[false]]) := by
    intro b pk cs ss hG hP
    rw [verL, Machine.run_andThenLin, hP, PMF.pure_bind,
      run_loop_st p k f g hf hfl hn (finVM p k) _ cs ss hG, finVM,
      run_fixM_of_le _ _ (length_stW_le p k _ cs ss _ _ hG le_rfl
        (by rw [length_sigVals, hG.csLen])
        (words_sigVals p f hfl ss hG.xsLen hG.words cs hG.csLen))]
    congr 1
    simp [finVF, stW]
  have hauxB : ∀ b : Bool, (encodeTuple [[b], encodeTuple ys]).length ≤ auxBound p := by
    intro b
    rw [PRFMAC.length_two, hpk, hysl]
    simp only [List.length_singleton]
    unfold auxBound wordsLen
    omega
  have hdummy : Good p (encodeTuple [[false], encodeTuple ys]) (vCounts p P m) (dummy p) :=
    ⟨hauxB false, hcsl, vCounts_le p P m, by simp [dummy], by simp [dummy]⟩
  by_cases hx : x.length ≤ prepVBound p
  · by_cases hv : ValidSig p σ
    · have hP : (prepVM p k P).run x = PMF.pure (stW p k (encodeTuple [[true], encodeTuple ys])
          (vCounts p P m) 0 (Classical.choose hv)) := by
        rw [prepVM, run_fixM_of_le _ _ hx, hxd, prepVF_eq, dif_pos hv]
      obtain ⟨hd, hsw⟩ := Classical.choose_spec hv
      have hG : Good p (encodeTuple [[true], encodeTuple ys]) (vCounts p P m)
          (Classical.choose hv) :=
        ⟨hauxB true, hcsl, vCounts_le p P m, Lamport.decodeArgs_length hd, hsw⟩
      rw [hfin _ _ _ _ hG hP, decL_encodeTuple]
      congr 1
      by_cases hacc : Accepts p f P ys m σ
      · obtain ⟨ss', hd', -, heq⟩ := (accepts_iff p P f hR ys hysl m σ hm).1 hacc
        rw [hd] at hd'
        cases hd'
        simp [verifyOut, hacc, heq]
      · have hne : ¬(true = true ∧ sigVals f (Classical.choose hv) (vCounts p P m) = ys) :=
          fun h => hacc ((accepts_iff p P f hR ys hysl m σ hm).2 ⟨_, hd, hsw, h.2⟩)
        rw [if_neg hne]
        simp [verifyOut, hacc]
    · have hP : (prepVM p k P).run x = PMF.pure (stW p k (encodeTuple [[false], encodeTuple ys])
          (vCounts p P m) 0 (dummy p)) := by
        rw [prepVM, run_fixM_of_le _ _ hx, hxd, prepVF_eq, dif_neg hv]
      rw [hfin _ _ _ _ hdummy hP]
      have hacc : ¬Accepts p f P ys m σ := fun h => hv (validSig_of_accepts p P f h)
      simp [verifyOut, hacc]
  · have hP : (prepVM p k P).run x = PMF.pure (stW p k (encodeTuple [[false], [] ])
        (List.replicate p.chains 0) 0 (dummy p)) := by
      rw [prepVM, run_fixM, cut, if_neg hx]
      rfl
    have hG : Good p (encodeTuple [[false], [] ]) (List.replicate p.chains 0) (dummy p) :=
      ⟨by rw [PRFMAC.length_two]; simp [auxBound], by simp, by simp, by simp [dummy],
        by simp [dummy]⟩
    rw [hfin _ _ _ _ hG hP]
    have hacc : ¬Accepts p f P ys m σ := by
      intro h
      obtain ⟨ss, hd, hsw⟩ := validSig_of_accepts p P f h
      have hsl := Lamport.decodeArgs_length hd
      apply hx
      rw [hxd, ← Lamport.decodeArgs_spec hd, PRFMAC.length_four, hpk, hysl,
        length_encodeTuple_eq ss p.len hsw, hsl, hm, prepVBound, sigPw, wordsLen]
      omega
    simp [verifyOut, hacc]

/-- **The law of `V`.** -/
theorem verify_impl (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) (hR : IntoRange p.msgLen p.iters p.chains P) (xs : List (List Bool))
    (hxs : xs.length = p.chains) (hw : ∀ x ∈ xs, x.length = p.len) (m σ : List Bool)
    (hm : m.length = p.msgLen) :
    Signature.verify (sigParams p) (winternitzImpl p k P g) (encodeTuple (xs.map f^[p.iters])) m σ =
      PMF.pure (verifyOut p f P (xs.map f^[p.iters]) m σ) := by
  unfold Signature.verify
  rw [out1_eq_map _ _ (by simp [Signature.sig, Signature.Alg.verify, Signature.Alg.sign,
    Signature.Alg.keyGen])]
  simp only [winternitzImpl, Lamport.verify_ne_keyGen, Lamport.verify_ne_sign, if_false]
  rw [run_verL p k P g f hf hfl hn hR xs hxs hw m σ hm, PMF.pure_map,
    PRFMAC.dec1_encodeTuple_single]

/-- **The laws `IsWinternitzN`.** -/
theorem isWinternitzN_impl (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) (hR : IntoRange p.msgLen p.iters p.chains P) :
    IsWinternitzN p P f (winternitzImpl p k P g) :=
  ⟨keyGen_impl p k P g f hf hfl hn, sign_impl p k P g f hf hfl hn hR,
    verify_impl p k P g f hf hfl hn hR⟩

/-! ### The cost -/

theorem cost_prep_loop_le (M₁ G R Q : Machine) (B K : ℕ) :
    (M₁.andThenLin (MLoop.loopMachine G R Q B K)).cost ≤
      500000 * M₁.cost * MLoop.loopC R Q B K * G.cost ^ 6 := by
  have h1 := Machine.cost_andThenLin_le_mul M₁ (MLoop.loopMachine G R Q B K)
  have h2 := MLoop.cost_loopMachine_le_pow G R Q B K
  calc _ ≤ 500000 * M₁.cost * (MLoop.loopMachine G R Q B K).cost := h1
    _ ≤ 500000 * M₁.cost * (MLoop.loopC R Q B K * G.cost ^ 6) := by gcongr
    _ = _ := by ring

/-- **The cost constant**: depends only on `λ, k, n, d, v, N` and `P`. -/
noncomputable def winternitzC : ℕ :=
  500000 * (sampM p k).cost * MLoop.loopC (stepM p k) (finGM p k) (stBound p k)
      (p.chains * p.iters) +
    500000 * (prepSM p k P).cost * MLoop.loopC (stepM p k) (finSM p k) (stBound p k)
      (p.chains * p.iters) +
    500000 * (prepVM p k P).cost * MLoop.loopC (stepM p k) (finVM p k) (stBound p k)
      (p.chains * p.iters)

/-- **The cost of the Winternitz machines**: `winternitzC · cost(g)^6`. -/
theorem cost_winternitzImpl_le :
    Signature.cost (winternitzImpl p k P g) ≤ winternitzC p k P * IterOneWay.cost g ^ 6 := by
  set G := g.machine IterOneWay.Alg.eval with hG
  have ec : IterOneWay.cost g = G.cost := rfl
  have e : Signature.cost (winternitzImpl p k P g) =
      ((winternitzImpl p k P g).machine Signature.Alg.keyGen).cost +
        ((winternitzImpl p k P g).machine Signature.Alg.sign).cost +
        ((winternitzImpl p k P g).machine Signature.Alg.verify).cost := by
    simp only [Signature.cost, Machine.cost]; ring
  have h1 : ((winternitzImpl p k P g).machine Signature.Alg.keyGen).cost ≤
      500000 * (sampM p k).cost * MLoop.loopC (stepM p k) (finGM p k) (stBound p k)
        (p.chains * p.iters) * G.cost ^ 6 := by
    simp only [winternitzImpl, if_true]
    exact cost_prep_loop_le _ _ _ _ _ _
  have h2 : ((winternitzImpl p k P g).machine Signature.Alg.sign).cost ≤
      500000 * (prepSM p k P).cost * MLoop.loopC (stepM p k) (finSM p k) (stBound p k)
        (p.chains * p.iters) * G.cost ^ 6 := by
    simp only [winternitzImpl, Lamport.sign_ne_keyGen, if_false, if_true]
    exact cost_prep_loop_le _ _ _ _ _ _
  have h3 : ((winternitzImpl p k P g).machine Signature.Alg.verify).cost ≤
      500000 * (prepVM p k P).cost * MLoop.loopC (stepM p k) (finVM p k) (stBound p k)
        (p.chains * p.iters) * G.cost ^ 6 := by
    simp only [winternitzImpl, Lamport.verify_ne_keyGen, Lamport.verify_ne_sign, if_false]
    exact cost_prep_loop_le _ _ _ _ _ _
  rw [e, ec, winternitzC, Nat.add_mul, Nat.add_mul]
  omega

end Machines

end Foundations.Winternitz
