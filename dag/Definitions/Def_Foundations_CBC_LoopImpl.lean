import Definitions.Def_Foundations_CBC_Impl
import Definitions.Def_Foundations_MachineLoop

/-!
# CBC mode with one re-entered copy of the block cipher (Boneh–Shoup Theorem 5.4)

`Def_Foundations_CBC_Impl` builds the machines of CBC mode by unrolling `ℓ` blocks with
`Machine.andThenLin` (`CBCI.repsG`, `CTRI.reps`): each block holds a copy of the block cipher's
machine, so the cost is `≤ cbcK · cost(bc)^ℓ`. This file replaces the unrolled chains by the
re-entrant loop of `Def_Foundations_MachineLoop` (`MLoop.loopMachine`, one copy of the block
cipher's machine re-entered in each of the `ℓ` rounds) with the same round machines:

* encryption `encLM = randM(sampFE) ⨟ loopMachine E stepE finE SB ℓ` (`E` the block cipher's
  encryption machine, `stepE`, `finE` the fixed step and output machines of `CBCI.encM`);
* decryption `decLM = fixM(prepDF) ⨟ loopMachine D stepD finD stBound ℓ` (those of `CBCI.decM`).

## Main results

* `run_loop_of_blocks` (generic): if the states `St 0, …, St K` are pairs `⟨u, r⟩` and one block
  "the machine `M` on the first frame, then `step`" maps `St i` to `St (i + 1)`, then the loop
  machine and the unrolled chain `CBCI.repsG` both map `St 0` to `Fin.run (St K)`.
* `run_encLM`, `run_decLM`: the loop machines have the runs of `CBCI.encM`, `CBCI.decM` on the
  inputs of the cipher; hence `isCBCImpl_cbcLoopImpl` (the laws `CBC.IsCBCImpl`).
* **`cost_cbcLoopImpl_le`**: `Cipher.cost ≤ cbcLK · BlockCipher.cost(bc)^6`, with `cbcLK`
  depending only on the parameters (polynomial in `ℓ`): **degree 6 in the cost of the block
  cipher, whatever `ℓ`** (`MLoop.cost_loopMachine_le_pow`).
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.CBCL

open SigabaNeo Cslib Turing Foundations.Glue Foundations.CBC Foundations.CBCI
open Foundations.Iterate

/-! ### Loops of blocks -/

section Generic

variable (S N K : ℕ) (M step Fin : Machine) (St : ℕ → List Bool)

/-- The kernel of one round on a state word `⟨u, r⟩`. -/
noncomputable def roundLaw (y : List Bool) : PMF (List Bool) :=
  (M.run ((decL y).getD 0 [])).bind fun w =>
    step.run (MultiTapeTM.frame w ++ encodeTuple [(decL y).getD 1 []])

theorem repsG_of_blocks
    (hB : ∀ i < K, (blockG S M step).run (St i) = PMF.pure (St (i + 1))) :
    ∀ j i, i + j = K → (repsG S M step Fin j).run (St i) = Fin.run (St K)
  | 0, i, h => by rw [repsG, show i = K by omega]
  | j + 1, i, h => by
    rw [repsG, Machine.run_andThenLin, hB i (by omega), PMF.pure_bind]
    exact repsG_of_blocks hB j (i + 1) (by omega)

/-- **A loop of blocks**: the loop machine and the unrolled chain both map `St 0` to
`Fin.run (St K)`. -/
theorem run_loop_of_blocks
    (hSt : ∀ i < K, (∃ u r, St i = encodeTuple [u, r]) ∧ (St i).length ≤ S)
    (hB : ∀ i < K, (blockG S M step).run (St i) = PMF.pure (St (i + 1)))
    (hN : (St 0).length ≤ N) :
    (MLoop.loopMachine M step Fin N K).run (St 0) = Fin.run (St K) ∧
      (repsG S M step Fin K).run (St 0) = Fin.run (St K) := by
  refine ⟨?_, repsG_of_blocks S K M step Fin St hB K 0 (by omega)⟩
  have hk : ∀ i < K, roundLaw M step (St i) = PMF.pure (St (i + 1)) := by
    intro i hi
    obtain ⟨⟨u, r, hur⟩, hl⟩ := hSt i hi
    have h := hB i hi
    rw [hur, run_blockG S M step u r (by rw [← hur]; exact hl)] at h
    rw [hur, roundLaw]
    simp only [decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
    rw [← h]
    rfl
  let Inv : ℕ → List Bool → Prop := fun j y => j ≤ K ∧ y = St (K - j)
  have hround : ∀ j y, Inv (j + 1) y → ∃ u rest, y = MultiTapeTM.frame u ++ rest ∧
      ((M.run u).bind fun w => step.run (MultiTapeTM.frame w ++ rest)) = roundLaw M step y := by
    rintro j y ⟨hj, rfl⟩
    obtain ⟨⟨u, r, hur⟩, -⟩ := hSt (K - (j + 1)) (by omega)
    refine ⟨u, encodeTuple [r], by rw [hur, Tape.Prog.encodeTuple_cons], ?_⟩
    rw [hur, roundLaw]
    simp [decL_encodeTuple]
  have hinv : ∀ j y, Inv (j + 1) y → ∀ z ∈ (roundLaw M step y).support, Inv j z := by
    rintro j y ⟨hj, rfl⟩ z hz
    rw [hk _ (by omega), PMF.support_pure, Set.mem_singleton_iff] at hz
    refine ⟨by omega, ?_⟩
    rw [hz]
    congr 1
    omega
  have hkp : ∀ j, j ≤ K → kpow (roundLaw M step) j (St (K - j)) = PMF.pure (St K) := by
    intro j
    induction j with
    | zero => intro _; rw [kpow, Nat.sub_zero]
    | succ j ih =>
      intro hj
      show (roundLaw M step _).bind _ = _
      rw [hk _ (by omega), PMF.pure_bind, show K - (j + 1) + 1 = K - j by omega]
      exact ih (by omega)
  have h0 : Inv K (St 0) := ⟨le_rfl, by rw [Nat.sub_self]⟩
  rw [MLoop.run_loopMachine (roundLaw M step) Inv hround hinv N K _ h0 hN]
  have := hkp K le_rfl
  rw [Nat.sub_self] at this
  rw [this, PMF.pure_bind]

/-- `CTRI.reps` is the unrolled chain `CBCI.repsG` of its blocks. -/
theorem reps_eq_repsG (ℓ XB L auxB : ℕ) (M Fin : Machine) : ∀ j,
    CTRI.reps ℓ XB L auxB M Fin j =
      repsG (CTRI.stBound ℓ XB L auxB) M (CTRI.stepM ℓ XB L auxB) Fin j
  | 0 => rfl
  | j + 1 => by
    rw [CTRI.reps, repsG, reps_eq_repsG ℓ XB L auxB M Fin j]
    rfl

end Generic

/-! ### The machines -/

section Gen

variable (p : Cipher.Params) (pB : BlockCipher.Params) (ℓ : ℕ)

/-- **The machine of `E'` with a loop** (`n ≥ 1`): the sampling, the loop of `ℓ` rounds re-entering
`E`'s machine `M`, the output. -/
noncomputable def encLM (M : Machine) : Machine :=
  (randM (inBd p pB) pB.blockLen (sampFE pB ℓ) []).andThenLin
    (MLoop.loopMachine M (fixM (SB pB ℓ) (stepFE pB) []) (fixM (SB pB ℓ) finFE []) (SB pB ℓ) ℓ)

/-- **The machine of `D'` with a loop** (`n ≥ 1`). -/
noncomputable def decLM (M : Machine) : Machine :=
  (fixM (inBd p pB) (prepDF pB ℓ) []).andThenLin
    (MLoop.loopMachine M (CTRI.stepM ℓ (XB pB) pB.blockLen (auxBD pB ℓ))
      (fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF [])
      (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) ℓ)

end Gen

/-! ### The runs -/

section Runs

variable (p : Cipher.Params) (pB : BlockCipher.Params) (ℓ : ℕ) (bc : Impl BlockCipher.sig)

/-- The states of encryption are pairs of bounded length. -/
theorem stE_spec (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (msP : List (List Bool)) (hmsP : msP.length = ℓ)
    (hms : ∀ m ∈ msP, m.length = pB.blockLen) (a : List Bool) (ha : a.length ≤ ℓ)
    (x : List Bool) (hx : x.length = pB.blockLen) (i : ℕ) (hi : i ≤ ℓ) :
    (∃ u r, stE pB k msP a (csAt (eF pB bc k) x msP i) = encodeTuple [u, r]) ∧
      (stE pB k msP a (csAt (eF pB bc k) x msP i)).length ≤ SB pB ℓ ∧
      (csAt (eF pB bc k) x msP i).length = i + 1 ∧
      ∀ c ∈ csAt (eF pB bc k) x msP i, c.length = pB.blockLen := by
  have hel : ∀ z, z.length = pB.blockLen → (eF pB bc k z).length = pB.blockLen :=
    fun z hz => (hM_enc pB bc hC hn k hk z hz).2
  have hlen : (csAt (eF pB bc k) x msP i).length = i + 1 := by
    simp [csAt, length_chainE]; omega
  have hc : ∀ c ∈ csAt (eF pB bc k) x msP i, c.length = pB.blockLen := by
    intro c hc'
    simp only [csAt, List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact hx
    · exact mem_chainE _ _ hel _ x (fun m hm => hms m (List.mem_of_mem_take hm)) c hc'
  refine ⟨⟨_, _, rfl⟩, ?_, hlen, hc⟩
  have h1 := length_callE_le pB k hk msP (csAt (eF pB bc k) x msP i) (by
    by_cases h : i < msP.length
    · rw [hlen, Nat.add_sub_cancel, List.getD_eq_getElem _ _ h]
      exact (hms _ (List.getElem_mem h)).le
    · rw [hlen, Nat.add_sub_cancel, List.getD_eq_default _ _ (by omega)]; simp)
  have h2 := length_dataE pB ℓ k hk msP hmsP hms a ha _ (by omega) hc
  rw [stE, PRFMAC.length_two, SB]
  have : pB.blockLen ≤ XB pB := by unfold XB; omega
  omega

/-- **One block of encryption** on the states `csAt i`. -/
theorem blockE_step (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (msP : List (List Bool)) (hmsP : msP.length = ℓ)
    (hms : ∀ m ∈ msP, m.length = pB.blockLen) (a : List Bool) (ha : a.length ≤ ℓ)
    (x : List Bool) (hx : x.length = pB.blockLen) (i : ℕ) (hi : i < ℓ) :
    (blockG (SB pB ℓ) (bc.machine BlockCipher.Alg.enc) (fixM (SB pB ℓ) (stepFE pB) [])).run
        (stE pB k msP a (csAt (eF pB bc k) x msP i)) =
      PMF.pure (stE pB k msP a (csAt (eF pB bc k) x msP (i + 1))) := by
  obtain ⟨-, -, hlen, hc⟩ := stE_spec pB ℓ bc hC hn k hk msP hmsP hms a ha x hx i hi.le
  rw [run_blockE pB ℓ bc hC hn k hk msP hmsP hms a ha _ (by omega) (by omega) hc]
  have hi' : i < msP.length := by omega
  congr 2
  rw [hlen, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi']
  simp only [csAt]
  rw [List.take_succ_eq_append_getElem hi', chainE_append]
  simp [chainE]

/-- **The loop machine of `E'` runs as the unrolled machine** on the inputs of the cipher. -/
theorem run_encLM (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (msg : List Bool) (hmL : msg.length ≤ CTRI.msgMax p)
    (hv : CTR.blocks pB.blockLen msg ≤ ℓ)
    (hL : CTR.blocks pB.blockLen msg * pB.blockLen = msg.length) :
    (encLM p pB ℓ (bc.machine BlockCipher.Alg.enc)).run
        (encodeTuple [Cipher.paramsWord p, k, msg]) =
      (encM p pB ℓ (bc.machine BlockCipher.Alg.enc)).run
        (encodeTuple [Cipher.paramsWord p, k, msg]) := by
  have hin : (encodeTuple [Cipher.paramsWord p, k, msg]).length ≤ inBd p pB := by
    rw [PRFMAC.length_three, hk, inBd]; omega
  obtain ⟨hmsP, hms⟩ := padMs_spec pB ℓ msg hv hL
  rw [encLM, encM, Machine.run_andThenLin, Machine.run_andThenLin, run_randM _ _ hin,
    PMF.bind_map, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  have hxl : x.length = pB.blockLen := BitString.length_of_mem_support_uniformList hx
  have ha : (List.replicate (CTR.blocks pB.blockLen msg) true).length ≤ ℓ := by simp; omega
  simp only [Function.comp_apply, sampFE, decL_encodeTuple, List.getD_cons_succ,
    List.getD_cons_zero]
  have h0 : [x] = csAt (eF pB bc k) x (padMs pB ℓ msg) 0 := by simp [csAt, chainE]
  rw [h0]
  set St := fun i => stE pB k (padMs pB ℓ msg) (List.replicate (CTR.blocks pB.blockLen msg) true)
    (csAt (eF pB bc k) x (padMs pB ℓ msg) i)
  have hS := fun i (hi : i ≤ ℓ) => stE_spec pB ℓ bc hC hn k hk _ hmsP hms _ ha x hxl i hi
  have h := run_loop_of_blocks (SB pB ℓ) (SB pB ℓ) ℓ (bc.machine BlockCipher.Alg.enc)
    (fixM (SB pB ℓ) (stepFE pB) []) (fixM (SB pB ℓ) finFE []) St
    (fun i hi => ⟨(hS i hi.le).1, (hS i hi.le).2.1⟩)
    (fun i hi => blockE_step pB ℓ bc hC hn k hk _ hmsP hms _ ha x hxl i hi)
    (hS 0 (Nat.zero_le _)).2.1
  exact h.1.trans h.2.symm

/-- **The loop machine of `D'` runs as the unrolled machine** on the inputs of the cipher. -/
theorem run_decLM (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (x c : List Bool) (hx : x.length = pB.blockLen)
    (hcL : c.length ≤ CTRI.msgMax p) (hv : CTR.blocks pB.blockLen c ≤ ℓ)
    (hL : CTR.blocks pB.blockLen c * pB.blockLen = c.length) :
    (decLM p pB ℓ (bc.machine BlockCipher.Alg.dec)).run
        (encodeTuple [Cipher.paramsWord p, k, x ++ c]) =
      (decM p pB ℓ (bc.machine BlockCipher.Alg.dec)).run
        (encodeTuple [Cipher.paramsWord p, k, x ++ c]) := by
  have hin : (encodeTuple [Cipher.paramsWord p, k, x ++ c]).length ≤ inBd p pB := by
    rw [PRFMAC.length_three, hk, List.length_append, hx, inBd]; omega
  obtain ⟨hmsP, hms⟩ := padMs_spec pB ℓ c hv hL
  rw [decLM, decM, Machine.run_andThenLin, Machine.run_andThenLin, run_fixM_of_le _ _ hin,
    PMF.pure_bind, PMF.pure_bind]
  simp only [prepDF, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero]
  rw [List.take_left' hx, List.drop_left' hx]
  set n := pB.blockLen
  set v := CTR.blocks n c
  set xs := callsD pB k (padMs pB ℓ c)
  set aux := encodeTuple [x, List.replicate v true]
  set F := CTRI.outF (bc.machine BlockCipher.Alg.dec)
  have hxs : xs.length = ℓ := by simp [xs, callsD, hmsP]
  have hG : CTRI.Good ℓ (XB pB) (auxBD pB ℓ) aux xs := by
    refine ⟨by omega, fun w hw => ?_, ?_⟩
    · simp only [xs, callsD, List.mem_map] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      rw [PRFMAC.length_three, hk, hms y hy, XB]
    · rw [PRFMAC.length_two, hx, List.length_replicate, auxBD]; omega
  have hM : ∀ w ∈ xs, (bc.machine BlockCipher.Alg.dec).run w =
      PMF.pure (MultiTapeTM.frame (F w)) ∧ (F w).length = n := by
    intro w hw
    simp only [xs, callsD, List.mem_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact hM_dec pB bc hC hn k hk y (hms y hy)
  have h0 : CTRI.stW aux xs [] = CTRI.stW aux xs ((xs.take 0).map F) := by simp
  rw [h0, reps_eq_repsG]
  set St := fun i => CTRI.stW aux xs ((xs.take i).map F)
  have hys : ∀ i, ∀ y ∈ (xs.take i).map F, y.length = n := by
    intro i y hy
    simp only [List.mem_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact (hM w (List.mem_of_mem_take hw)).2
  have hlen : ∀ i, (St i).length ≤ CTRI.stBound ℓ (XB pB) n (auxBD pB ℓ) := fun i =>
    CTRI.length_stW_le ℓ (XB pB) n (auxBD pB ℓ) aux xs _ hG (by simp) (hys i)
  have h := run_loop_of_blocks (CTRI.stBound ℓ (XB pB) n (auxBD pB ℓ))
    (CTRI.stBound ℓ (XB pB) n (auxBD pB ℓ)) ℓ (bc.machine BlockCipher.Alg.dec)
    (CTRI.stepM ℓ (XB pB) n (auxBD pB ℓ))
    (fixM (CTRI.stBound ℓ (XB pB) n (auxBD pB ℓ)) finDF []) St
    (fun i _ => ⟨⟨_, _, rfl⟩, hlen i⟩)
    (fun i hi => CTRI.run_block_st ℓ (XB pB) n (auxBD pB ℓ) _ F aux xs hG hM i (by omega))
    (hlen 0)
  exact h.1.trans h.2.symm

end Runs

/-! ### The implementation -/

section Impl

variable (p : Cipher.Params) (pB : BlockCipher.Params) (ℓ : ℕ)

/-- **CBC mode with a random IV over the block cipher `bc`, with loops**, as an implementation. -/
noncomputable def cbcLoopImpl (bc : Impl BlockCipher.sig) : Impl Cipher.sig where
  machine a := if a = Cipher.Alg.enc then
      (if pB.blockLen = 0 then E0 p pB else encLM p pB ℓ (bc.machine BlockCipher.Alg.enc))
    else (if pB.blockLen = 0 then D0 p pB else decLM p pB ℓ (bc.machine BlockCipher.Alg.dec))
  deterministic a ha := by
    have hdD := bc.deterministic BlockCipher.Alg.dec rfl
    by_cases h : a = Cipher.Alg.enc
    · subst h; simp [Cipher.sig] at ha
    · simp only [if_neg h]
      split_ifs
      · exact deterministic_fixM _ _ _
      · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
          (MLoop.deterministic_loopMachine _ _ _ hdD (deterministic_fixM _ _ _)
            (deterministic_fixM _ _ _) _ _)

variable (bc : Impl BlockCipher.sig)

theorem machine_enc_loop :
    (cbcLoopImpl p pB ℓ bc).machine Cipher.Alg.enc =
      if pB.blockLen = 0 then E0 p pB else encLM p pB ℓ (bc.machine BlockCipher.Alg.enc) := by
  simp [cbcLoopImpl]

theorem machine_dec_loop :
    (cbcLoopImpl p pB ℓ bc).machine Cipher.Alg.dec =
      if pB.blockLen = 0 then D0 p pB else decLM p pB ℓ (bc.machine BlockCipher.Alg.dec) := by
  simp [cbcLoopImpl, Cipher.Alg.enc, Cipher.Alg.dec]

/-- **The laws of CBC mode** for the loop implementation, for every correct block cipher and
parameters whose messages are at most `ℓ` whole blocks. -/
theorem isCBCImpl_cbcLoopImpl (hC : BlockCipher.Correct pB bc) (hkey : p.keyLen = pB.keyLen)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg * pB.blockLen = msg.length) :
    IsCBCImpl p pB bc (cbcLoopImpl p pB ℓ bc) := by
  intro k hk
  have hk' : k.length = pB.keyLen := hk.trans hkey
  have h0 := isCBCImpl_cbcImpl p pB ℓ bc hC hkey hv hmsg k hk
  refine ⟨fun msg hM => ?_, fun x c hx hc => ?_⟩
  · rw [← h0.1 msg hM]
    unfold Cipher.enc
    rw [out1_eq_map _ Cipher.Alg.enc rfl, out1_eq_map _ Cipher.Alg.enc rfl, machine_enc_loop,
      machine_enc]
    by_cases hn0 : pB.blockLen = 0
    · rw [if_pos hn0, if_pos hn0]
    · rw [if_neg hn0, if_neg hn0,
        show Cipher.paramsWord p :: [k, msg] = [Cipher.paramsWord p, k, msg] from rfl,
        run_encLM p pB ℓ bc hC (Nat.pos_of_ne_zero hn0) k hk' msg (CTRI.le_msgMax p hM)
          (hv msg hM) (hmsg msg hM)]
  · rw [← (h0.2 x c hx hc)]
    unfold Cipher.dec
    rw [out1_eq_map _ Cipher.Alg.dec rfl, out1_eq_map _ Cipher.Alg.dec rfl, machine_dec_loop,
      machine_dec]
    by_cases hn0 : pB.blockLen = 0
    · rw [if_pos hn0, if_pos hn0]
    · rw [if_neg hn0, if_neg hn0,
        show Cipher.paramsWord p :: [k, x ++ c] = [Cipher.paramsWord p, k, x ++ c] from rfl,
        run_decLM p pB ℓ bc hC (Nat.pos_of_ne_zero hn0) k hk' x c hx (CTRI.le_msgMax p hc)
          (hv c hc) (hmsg c hc)]

/-- The cost factor of CBC mode with loops: depends only on the parameters and `ℓ`. -/
noncomputable def cbcLK : ℕ :=
  500000 * (randM (inBd p pB) pB.blockLen (sampFE pB ℓ) []).cost *
      MLoop.loopC (fixM (SB pB ℓ) (stepFE pB) []) (fixM (SB pB ℓ) finFE []) (SB pB ℓ) ℓ +
    500000 * (fixM (inBd p pB) (prepDF pB ℓ) []).cost *
      MLoop.loopC (CTRI.stepM ℓ (XB pB) pB.blockLen (auxBD pB ℓ))
        (fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF [])
        (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) ℓ +
    (E0 p pB).cost + (D0 p pB).cost

/-- **The cost of CBC mode with loops**: `≤ cbcLK · BlockCipher.cost(bc)^6`. -/
theorem cost_cbcLoopImpl_le :
    Cipher.cost (cbcLoopImpl p pB ℓ bc) ≤ cbcLK p pB ℓ * BlockCipher.cost bc ^ 6 := by
  set ME := bc.machine BlockCipher.Alg.enc
  set MD := bc.machine BlockCipher.Alg.dec
  set C := BlockCipher.cost bc
  have hEC : ME.cost ≤ C := by
    simp only [ME, C, BlockCipher.cost, Machine.cost]; omega
  have hDC : MD.cost ≤ C := by
    simp only [MD, C, BlockCipher.cost, Machine.cost]; omega
  have hX : 1 ≤ C ^ 6 := Nat.one_le_pow _ _ (lt_of_lt_of_le ME.one_le_cost hEC)
  have hc : Cipher.cost (cbcLoopImpl p pB ℓ bc) =
      ((cbcLoopImpl p pB ℓ bc).machine Cipher.Alg.enc).cost +
      ((cbcLoopImpl p pB ℓ bc).machine Cipher.Alg.dec).cost := by
    unfold Cipher.cost Machine.cost; ring
  rw [hc, machine_enc_loop, machine_dec_loop]
  set R := randM (inBd p pB) pB.blockLen (sampFE pB ℓ) []
  set LE := MLoop.loopC (fixM (SB pB ℓ) (stepFE pB) []) (fixM (SB pB ℓ) finFE []) (SB pB ℓ) ℓ
  set P := fixM (inBd p pB) (prepDF pB ℓ) []
  set LD := MLoop.loopC (CTRI.stepM ℓ (XB pB) pB.blockLen (auxBD pB ℓ))
    (fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF [])
    (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) ℓ
  have hE : (if pB.blockLen = 0 then E0 p pB else encLM p pB ℓ ME).cost ≤
      (500000 * R.cost * LE + (E0 p pB).cost) * C ^ 6 := by
    split_ifs
    · exact (Nat.le_mul_of_pos_right _ hX).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 := Machine.cost_andThenLin_le_mul R
        (MLoop.loopMachine ME (fixM (SB pB ℓ) (stepFE pB) []) (fixM (SB pB ℓ) finFE [])
          (SB pB ℓ) ℓ)
      have h2 := MLoop.cost_loopMachine_le_pow ME (fixM (SB pB ℓ) (stepFE pB) [])
        (fixM (SB pB ℓ) finFE []) (SB pB ℓ) ℓ
      have h3 : ME.cost ^ 6 ≤ C ^ 6 := Nat.pow_le_pow_left hEC 6
      calc (encLM p pB ℓ ME).cost ≤ 500000 * R.cost *
            (MLoop.loopMachine ME (fixM (SB pB ℓ) (stepFE pB) []) (fixM (SB pB ℓ) finFE [])
              (SB pB ℓ) ℓ).cost := h1
        _ ≤ 500000 * R.cost * (LE * C ^ 6) := by
            gcongr; exact h2.trans (by gcongr)
        _ ≤ _ := by nlinarith
  have hD : (if pB.blockLen = 0 then D0 p pB else decLM p pB ℓ MD).cost ≤
      (500000 * P.cost * LD + (D0 p pB).cost) * C ^ 6 := by
    split_ifs
    · exact (Nat.le_mul_of_pos_right _ hX).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 := Machine.cost_andThenLin_le_mul P
        (MLoop.loopMachine MD (CTRI.stepM ℓ (XB pB) pB.blockLen (auxBD pB ℓ))
          (fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF [])
          (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) ℓ)
      have h2 := MLoop.cost_loopMachine_le_pow MD (CTRI.stepM ℓ (XB pB) pB.blockLen (auxBD pB ℓ))
          (fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF [])
          (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) ℓ
      have h3 : MD.cost ^ 6 ≤ C ^ 6 := Nat.pow_le_pow_left hDC 6
      calc (decLM p pB ℓ MD).cost ≤ 500000 * P.cost *
            (MLoop.loopMachine MD (CTRI.stepM ℓ (XB pB) pB.blockLen (auxBD pB ℓ))
              (fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF [])
              (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) ℓ).cost := h1
        _ ≤ 500000 * P.cost * (LD * C ^ 6) := by
            gcongr; exact h2.trans (by gcongr)
        _ ≤ _ := by nlinarith
  calc _ ≤ _ := Nat.add_le_add hE hD
    _ = cbcLK p pB ℓ * C ^ 6 := by unfold cbcLK; ring

end Impl

end Foundations.CBCL
