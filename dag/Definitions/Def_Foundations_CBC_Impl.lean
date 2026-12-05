import Definitions.Def_Foundations_Impl_CBC_Bound
import Definitions.Def_Foundations_CTR_Impl

/-!
# CBC mode with a random IV as an explicit implementation (Boneh–Shoup Theorem 5.4)

For **any** correct implementation `bc` of `Foundations.BlockCipher` over `({0,1}^κ, {0,1}^n)` and
a bound `ℓ` on the number of blocks, this file builds the machines of the CBC cipher (`cbcImpl`)
with the laws `CBC.IsCBCImpl` (`isCBCImpl_cbcImpl`) and
`Cipher.cost ≤ cbcK · BlockCipher.cost(bc)^ℓ` (`cost_cbcImpl_le`).

## Encryption: an adaptive chain (for `n ≥ 1`)

A state is `⟨call, ⟨k, ⟨msP⟩, a, ⟨cs⟩⟩⟩`: the produced blocks `cs = [c₀, …, c_i]`, the message
blocks `msP` padded with zero blocks to `ℓ` blocks, `a` of the message's number `v` of blocks
(`1^v`), and the next call word `call = ⟨pw_E, k, msP[i] ⊕ c_i⟩` of `E`'s machine. A block runs
`E`'s machine on the call word (`Carry.onFirst`) and a fixed step machine (`Glue.fixM`) appends
the decoded answer to `cs` and writes the next call word. `encM = sampE ⨟ ℓ blocks ⨟ finE`:
`sampE` (a fixed randomized machine, `Glue.randM`) draws `c₀ ←R {0,1}^n` and writes the first
state; `finE` outputs `c₀ ‖ … ‖ c_v`. The extra calls (for `v < ℓ`) run `E` on `n`-bit words, are
deterministic and do not change the law (`chainE_append`: the chain of a prefix is a prefix).

## Decryption (for `n ≥ 1`)

The call words `⟨pw_E, k, c_j⟩` of `D` are known in advance, so `decM` is the chain of
`Def_Foundations_CTR_Impl` (`CTRI.reps`) over them; the final machine outputs
`(D(k, c₀) ⊕ x) ‖ (D(k, c₁) ⊕ c₀) ‖ …` for the first `v` blocks. `D`'s machine answers with an
`n`-bit word on every `n`-bit word: `E(k, ·)` is injective on `{0,1}^n` (correctness), hence
onto (`enc_surj`), and `D(k, E(k, x)) = x`.

For `n = 0` every message is empty and `E`, `D` are fixed machines.

## Cost

`Machine.andThenLin` multiplies costs, so each mode costs `≤ (500000 · blockK · cost M)^ℓ · c` with
`M` the block cipher's machine: **polynomial of degree `ℓ` in the cost of the block cipher**.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.CBCI

open SigabaNeo Cslib Turing Foundations.Glue Foundations.CBC

/-! ### An adaptive chain of calls -/

section Chain

variable (S : ℕ)

/-- **A block**: one call of `M` on the first word of a state `⟨u, r⟩`, then `step`. -/
noncomputable def blockG (M step : Machine) : Machine :=
  (Carry.onFirst M S).andThenLin step

/-- **`j` blocks, then `Fin`.** -/
noncomputable def repsG (M step Fin : Machine) : ℕ → Machine
  | 0 => Fin
  | j + 1 => (blockG S M step).andThenLin (repsG M step Fin j)

theorem run_blockG (M step : Machine) (u r : List Bool)
    (hlen : (encodeTuple [u, r]).length ≤ S) :
    (blockG S M step).run (encodeTuple [u, r]) =
      (M.run u).bind (fun w => step.run (encodeTuple [w, r])) := by
  rw [blockG, Machine.run_andThenLin, Glue.encodeTuple_two u r,
    Carry.run_onFirst _ _ _ _ (by rwa [← Glue.encodeTuple_two]), PMF.bind_map]
  rfl

theorem deterministic_repsG (M step Fin : Machine) (hM : M.Deterministic)
    (hs : step.Deterministic) (hF : Fin.Deterministic) :
    ∀ j, (repsG S M step Fin j).Deterministic
  | 0 => hF
  | j + 1 => Carry.deterministic_andThenLin _ _
      (Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst M hM _) hs)
      (deterministic_repsG M step Fin hM hs hF j)

/-- The cost factor of a block, per unit of cost of `M`. -/
noncomputable def blockGK (step : Machine) : ℕ :=
  500000 * Carry.onFirstFactor S * step.cost

theorem cost_blockG_le (M step : Machine) : (blockG S M step).cost ≤ blockGK S step * M.cost := by
  have h1 := Machine.cost_andThenLin_le_mul (Carry.onFirst M S) step
  have h2 := Carry.cost_onFirst_le M S
  calc (blockG S M step).cost ≤ 500000 * (Carry.onFirst M S).cost * step.cost := h1
    _ ≤ 500000 * (Carry.onFirstFactor S * M.cost) * step.cost := by gcongr
    _ = blockGK S step * M.cost := by unfold blockGK; ring

theorem cost_repsG_le (M step Fin : Machine) :
    ∀ j, (repsG S M step Fin j).cost ≤ (500000 * blockGK S step) ^ j * M.cost ^ j * Fin.cost
  | 0 => by simp [repsG]
  | j + 1 => by
    have h1 := Machine.cost_andThenLin_le_mul (blockG S M step) (repsG S M step Fin j)
    have h2 := cost_blockG_le S M step
    have h3 := cost_repsG_le M step Fin j
    calc (repsG S M step Fin (j + 1)).cost
        ≤ 500000 * (blockG S M step).cost * (repsG S M step Fin j).cost := h1
      _ ≤ 500000 * (blockGK S step * M.cost) *
          ((500000 * blockGK S step) ^ j * M.cost ^ j * Fin.cost) := by gcongr
      _ = (500000 * blockGK S step) ^ (j + 1) * M.cost ^ (j + 1) * Fin.cost := by ring

end Chain

/-! ### Chains of a deterministic function -/

theorem chainE_append (e : List Bool → List Bool) : ∀ (a b : List (List Bool)) (c : List Bool),
    chainE e c (a ++ b) = chainE e c a ++ chainE e ((c :: chainE e c a).getLastD []) b
  | [], b, c => by simp [chainE]
  | m :: a, b, c => by
    simp only [List.cons_append, chainE]
    rw [chainE_append e a b]
    simp [List.getLastD_cons]

theorem length_chainE (e : List Bool → List Bool) : ∀ (ms : List (List Bool)) (c : List Bool),
    (chainE e c ms).length = ms.length
  | [], _ => rfl
  | m :: ms, c => by simp [chainE, length_chainE e ms]

theorem mem_chainE (e : List Bool → List Bool) (n : ℕ) (he : ∀ x, x.length = n → (e x).length = n) :
    ∀ (ms : List (List Bool)) (c : List Bool), (∀ m ∈ ms, m.length = n) →
      ∀ y ∈ chainE e c ms, y.length = n
  | [], _, _, y, hy => by simp [chainE] at hy
  | m :: ms, c, hms, y, hy => by
    simp only [chainE, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact he _ (by rw [OTP.length_xorWord]; exact hms m List.mem_cons_self)
    · exact mem_chainE e n he ms _ (fun x hx => hms x (List.mem_cons_of_mem _ hx)) y hy

theorem chainW_det (n : ℕ) (g : List Bool → PMF (List Bool)) (e : List Bool → List Bool)
    (hg : ∀ x, x.length = n → g x = PMF.pure (e x)) :
    ∀ (ms : List (List Bool)) (c : List Bool), (∀ m ∈ ms, m.length = n) →
      chainW g c ms = PMF.pure (chainE e c ms).flatten
  | [], c, _ => by simp [chainW, chainE]
  | m :: ms, c, hms => by
    have hx : (OTP.xorWord m c).length = n := by
      rw [OTP.length_xorWord]; exact hms m List.mem_cons_self
    rw [chainW, hg _ hx, PMF.pure_bind,
      chainW_det n g e hg ms _ (fun y hy => hms y (List.mem_cons_of_mem _ hy)), PMF.pure_map]
    simp [chainE]

theorem decChain_det (n : ℕ) (gInv : List Bool → PMF (List Bool)) (d : List Bool → List Bool)
    (hd : ∀ y, y.length = n → gInv y = PMF.pure (d y)) :
    ∀ (ys : List (List Bool)) (x : List Bool), (∀ y ∈ ys, y.length = n) →
      decChain gInv x ys = PMF.pure (List.zipWith OTP.xorWord (ys.map d) (x :: ys)).flatten
  | [], x, _ => by simp [decChain]
  | y :: ys, x, hys => by
    rw [decChain, hd y (hys y List.mem_cons_self), PMF.pure_bind,
      decChain_det n gInv d hd ys y (fun z hz => hys z (List.mem_cons_of_mem _ hz)), PMF.pure_map]
    simp

theorem zipWith_append_right {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l₂ l₃ : List β), l.length ≤ l₂.length →
      List.zipWith f l (l₂ ++ l₃) = List.zipWith f l l₂
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l₂, l₃, h => by
    simp only [List.cons_append, List.zipWith_cons_cons]
    rw [zipWith_append_right f l l₂ l₃ (by simpa using h)]

/-! ### Words -/

section Gen

variable (p : Cipher.Params) (pB : BlockCipher.Params) (ℓ : ℕ)

/-- The block cipher's parameter word. -/
def pwB : List Bool := BlockCipher.paramsWord pB

/-- The call word of `E` on the state with the blocks `cs`. -/
def callE (k : List Bool) (msP cs : List (List Bool)) : List Bool :=
  encodeTuple [pwB pB, k, OTP.xorWord (msP.getD (cs.length - 1) []) (cs.getLastD [])]

/-- The data of the state with the blocks `cs`. -/
def dataE (k : List Bool) (msP : List (List Bool)) (a : List Bool) (cs : List (List Bool)) :
    List Bool :=
  encodeTuple [k, encodeTuple msP, a, encodeTuple cs]

/-- **The state of encryption.** -/
def stE (k : List Bool) (msP : List (List Bool)) (a : List Bool) (cs : List (List Bool)) :
    List Bool :=
  encodeTuple [callE pB k msP cs, dataE k msP a cs]

/-- The step of encryption: append the decoded answer and write the next call word. -/
noncomputable def stepFE (y : List Bool) : List Bool :=
  stE pB ((decL ((decL y).getD 1 [])).getD 0 []) (decL ((decL ((decL y).getD 1 [])).getD 1 []))
    ((decL ((decL y).getD 1 [])).getD 2 [])
    (decL ((decL ((decL y).getD 1 [])).getD 3 []) ++ [StreamCipher.dec1 ((decL y).getD 0 [])])

/-- The output of encryption: `c₀ ‖ … ‖ c_v`. -/
noncomputable def finFE (y : List Bool) : List Bool :=
  encodeTuple [((decL ((decL ((decL y).getD 1 [])).getD 3 [])).take
    (((decL ((decL y).getD 1 [])).getD 2 []).length + 1)).flatten]

/-- The bound on call words. -/
def XB : ℕ := 2 * (pwB pB).length + 2 * pB.keyLen + 2 * pB.blockLen + 3

/-- The bound on the data. -/
def DB : ℕ := 2 * pB.keyLen + 2 * (ℓ * (2 * pB.blockLen + 1)) + 2 * ℓ +
  2 * ((ℓ + 1) * (2 * pB.blockLen + 1)) + 4

/-- The bound on states and step inputs. -/
def SB : ℕ := 2 * XB pB + 2 * DB pB ℓ + 4 * pB.blockLen + 4

/-- The padded message blocks. -/
def padMs (msg : List Bool) : List (List Bool) :=
  chunks pB.blockLen (CTR.blocks pB.blockLen msg) msg ++
    List.replicate (ℓ - CTR.blocks pB.blockLen msg) (List.replicate pB.blockLen false)

/-- The bound on the inputs of `E` and `D`. -/
def inBd : ℕ := 2 * (Cipher.paramsWord p).length + 2 * pB.keyLen +
  2 * (pB.blockLen + CTRI.msgMax p) + 3

/-- The sampling of `E` on its input `⟨pw, k, msg⟩` and the coins `x`. -/
noncomputable def sampFE (inp x : List Bool) : List Bool :=
  stE pB ((decL inp).getD 1 []) (padMs pB ℓ ((decL inp).getD 2 []))
    (List.replicate (CTR.blocks pB.blockLen ((decL inp).getD 2 [])) true) [x]

/-- **The machine of `E'`** (`n ≥ 1`): the sampling, `ℓ` calls of `E`, the output. -/
noncomputable def encM (M : Machine) : Machine :=
  (randM (inBd p pB) pB.blockLen (sampFE pB ℓ) []).andThenLin
    (repsG (SB pB ℓ) M (fixM (SB pB ℓ) (stepFE pB) []) (fixM (SB pB ℓ) finFE []) ℓ)

end Gen

/-! ### The law of encryption -/

section EncLaw

variable (p : Cipher.Params) (pB : BlockCipher.Params) (ℓ : ℕ) (bc : Impl BlockCipher.sig)

/-- The decoded answer of `E`'s machine on the call word of `z`. -/
noncomputable def eF (k z : List Bool) : List Bool :=
  CTRI.outF (bc.machine BlockCipher.Alg.enc) (encodeTuple [pwB pB, k, z])

theorem enc_eq_eF (k z : List Bool) : BlockCipher.enc pB bc k z = PMF.pure (eF pB bc k z) := by
  obtain ⟨w, hw, ho⟩ := CTRI.run_outF (bc.machine BlockCipher.Alg.enc)
    (bc.deterministic BlockCipher.Alg.enc rfl) (encodeTuple [pwB pB, k, z])
  rw [BlockCipher.enc, out1_eq_map bc BlockCipher.Alg.enc rfl, show
    (BlockCipher.paramsWord pB :: [k, z]) = [pwB pB, k, z] from rfl, hw, PMF.pure_map, eF, ho]

theorem hM_enc (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (z : List Bool) (hz : z.length = pB.blockLen) :
    (bc.machine BlockCipher.Alg.enc).run (encodeTuple [pwB pB, k, z]) =
      PMF.pure (MultiTapeTM.frame (eF pB bc k z)) ∧ (eF pB bc k z).length = pB.blockLen := by
  obtain ⟨w, hw, ho⟩ := CTRI.run_outF (bc.machine BlockCipher.Alg.enc)
    (bc.deterministic BlockCipher.Alg.enc rfl) (encodeTuple [pwB pB, k, z])
  have hl : (eF pB bc k z).length = pB.blockLen := by
    refine (hC k z hk hz).1 _ ?_
    rw [enc_eq_eF]; exact (PMF.mem_support_pure_iff _ _).mpr rfl
  refine ⟨?_, hl⟩
  rw [hw, eF, ho]
  congr 1
  refine StreamCipher.frame_dec1 w ?_
  rw [← ho]; intro h; rw [eF] at hl; rw [h] at hl; simp at hl; omega

theorem length_four (a b c d : List Bool) :
    (encodeTuple [a, b, c, d]).length = 2 * a.length + 2 * b.length + 2 * c.length +
      2 * d.length + 4 := by
  simp only [length_encodeTuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem length_callE (k : List Bool) (hk : k.length = pB.keyLen) (msP cs : List (List Bool))
    (hm : (msP.getD (cs.length - 1) []).length = pB.blockLen) :
    (callE pB k msP cs).length = XB pB := by
  rw [callE, PRFMAC.length_three, OTP.length_xorWord, hm, hk, XB]

theorem length_dataE (k : List Bool) (hk : k.length = pB.keyLen) (msP : List (List Bool))
    (hmsP : msP.length = ℓ) (hms : ∀ m ∈ msP, m.length = pB.blockLen) (a : List Bool)
    (ha : a.length ≤ ℓ) (cs : List (List Bool)) (hcs : cs.length ≤ ℓ + 1)
    (hc : ∀ c ∈ cs, c.length = pB.blockLen) :
    (dataE k msP a cs).length ≤ DB pB ℓ := by
  rw [dataE, length_four, Glue.length_encodeTuple_eq msP _ hms, Glue.length_encodeTuple_eq cs _ hc,
    hk, hmsP, DB]
  have : cs.length * (2 * pB.blockLen + 1) ≤ (ℓ + 1) * (2 * pB.blockLen + 1) :=
    Nat.mul_le_mul_right _ hcs
  omega

/-- **One block of encryption.** -/
theorem run_blockE (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (msP : List (List Bool)) (hmsP : msP.length = ℓ)
    (hms : ∀ m ∈ msP, m.length = pB.blockLen) (a : List Bool) (ha : a.length ≤ ℓ)
    (cs : List (List Bool)) (hcs0 : 1 ≤ cs.length) (hcs : cs.length ≤ ℓ)
    (hc : ∀ c ∈ cs, c.length = pB.blockLen) :
    (blockG (SB pB ℓ) (bc.machine BlockCipher.Alg.enc) (fixM (SB pB ℓ) (stepFE pB) [])).run
        (stE pB k msP a cs) =
      PMF.pure (stE pB k msP a (cs ++ [eF pB bc k (OTP.xorWord (msP.getD (cs.length - 1) [])
        (cs.getLastD []))])) := by
  have hm : (msP.getD (cs.length - 1) []).length = pB.blockLen := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hms _ (List.getElem_mem _)
  have hz : (OTP.xorWord (msP.getD (cs.length - 1) []) (cs.getLastD [])).length = pB.blockLen := by
    rw [OTP.length_xorWord, hm]
  have hcl := length_callE pB k hk msP cs hm
  have hdl := length_dataE pB ℓ k hk msP hmsP hms a ha cs (by omega) hc
  rw [stE, run_blockG _ _ _ _ _ (by rw [PRFMAC.length_two, hcl, SB]; omega), callE,
    (hM_enc pB bc hC hn k hk _ hz).1, PMF.pure_bind, run_fixM_of_le]
  · congr 1
    simp only [stepFE, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, dataE]
    rw [← Tape.Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single]
  · rw [PRFMAC.length_two, Tape.Prog.length_frame, (hM_enc pB bc hC hn k hk _ hz).2, SB]
    have : pB.blockLen ≤ XB pB := by unfold XB; omega
    omega

/-- The blocks after `i` steps. -/
def csAt (eF' : List Bool → List Bool) (x : List Bool) (msP : List (List Bool)) (i : ℕ) :
    List (List Bool) :=
  x :: chainE eF' x (msP.take i)

/-- **The chain of encryption**: `j` blocks from the blocks after `i` steps (`i + j = ℓ`), then
`Fin`. -/
theorem run_repsE (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (msP : List (List Bool)) (hmsP : msP.length = ℓ)
    (hms : ∀ m ∈ msP, m.length = pB.blockLen) (a : List Bool) (ha : a.length ≤ ℓ)
    (x : List Bool) (hx : x.length = pB.blockLen) (Fin : Machine) :
    ∀ j i, i + j = ℓ →
      (repsG (SB pB ℓ) (bc.machine BlockCipher.Alg.enc) (fixM (SB pB ℓ) (stepFE pB) []) Fin j).run
          (stE pB k msP a (csAt (eF pB bc k) x msP i)) =
        Fin.run (stE pB k msP a (csAt (eF pB bc k) x msP ℓ))
  | 0, i, h => by rw [repsG, show i = ℓ by omega]
  | j + 1, i, h => by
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
    rw [repsG, Machine.run_andThenLin, run_blockE pB ℓ bc hC hn k hk msP hmsP hms a ha _
      (by omega) (by omega) hc, PMF.pure_bind]
    have hi : i < msP.length := by omega
    have e : csAt (eF pB bc k) x msP i ++ [eF pB bc k (OTP.xorWord
        (msP.getD ((csAt (eF pB bc k) x msP i).length - 1) [])
        ((csAt (eF pB bc k) x msP i).getLastD []))] = csAt (eF pB bc k) x msP (i + 1) := by
      rw [hlen, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
      simp only [csAt]
      rw [List.take_succ_eq_append_getElem hi, chainE_append]
      simp [chainE]
    rw [e]
    exact run_repsE hC hn k hk msP hmsP hms a ha x hx Fin j (i + 1) (by omega)

end EncLaw

section EncRun

variable (p : Cipher.Params) (pB : BlockCipher.Params) (ℓ : ℕ) (bc : Impl BlockCipher.sig)

theorem length_callE_le (k : List Bool) (hk : k.length = pB.keyLen) (msP cs : List (List Bool))
    (hm : (msP.getD (cs.length - 1) []).length ≤ pB.blockLen) :
    (callE pB k msP cs).length ≤ XB pB := by
  rw [callE, PRFMAC.length_three, OTP.length_xorWord, hk, XB]; omega

theorem padMs_spec (msg : List Bool) (hv : CTR.blocks pB.blockLen msg ≤ ℓ)
    (hL : CTR.blocks pB.blockLen msg * pB.blockLen = msg.length) :
    (padMs pB ℓ msg).length = ℓ ∧ ∀ m ∈ padMs pB ℓ msg, m.length = pB.blockLen := by
  refine ⟨by simp [padMs, length_chunks]; omega, fun m hm => ?_⟩
  simp only [padMs, List.mem_append, List.mem_replicate] at hm
  rcases hm with hm | ⟨-, rfl⟩
  · exact length_of_mem_chunks _ _ msg (le_of_eq hL) m hm
  · simp

/-- **The law of `E'`'s machine** (`n ≥ 1`). -/
theorem run_encM (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (msg : List Bool) (hmL : msg.length ≤ CTRI.msgMax p)
    (hv : CTR.blocks pB.blockLen msg ≤ ℓ)
    (hL : CTR.blocks pB.blockLen msg * pB.blockLen = msg.length) :
    ((encM p pB ℓ (bc.machine BlockCipher.Alg.enc)).run
        (encodeTuple [Cipher.paramsWord p, k, msg])).map StreamCipher.dec1 =
      encLaw pB.blockLen (BlockCipher.enc pB bc k) msg := by
  set n := pB.blockLen
  set v := CTR.blocks n msg
  have hin : (encodeTuple [Cipher.paramsWord p, k, msg]).length ≤ inBd p pB := by
    rw [PRFMAC.length_three, hk, inBd]; omega
  obtain ⟨hmsP, hms⟩ := padMs_spec pB ℓ msg hv hL
  have hel : ∀ z, z.length = n → (eF pB bc k z).length = n :=
    fun z hz => (hM_enc pB bc hC hn k hk z hz).2
  have hch : ∀ m ∈ chunks n v msg, m.length = n := length_of_mem_chunks n v msg (le_of_eq hL)
  rw [encM, Machine.run_andThenLin, run_randM _ _ hin, PMF.bind_map, PMF.map_bind, encLaw]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  have hxl : x.length = n := BitString.length_of_mem_support_uniformList hx
  have ha : (List.replicate v true).length ≤ ℓ := by simp; omega
  simp only [Function.comp_apply, sampFE, decL_encodeTuple, List.getD_cons_succ,
    List.getD_cons_zero]
  have h0 : [x] = csAt (eF pB bc k) x (padMs pB ℓ msg) 0 := by simp [csAt, chainE]
  rw [h0, run_repsE pB ℓ bc hC hn k hk _ hmsP hms _ ha x hxl _ ℓ 0 (by omega)]
  have hcsl : (csAt (eF pB bc k) x (padMs pB ℓ msg) ℓ).length = ℓ + 1 := by
    simp [csAt, length_chainE, hmsP]
  have hc : ∀ c ∈ csAt (eF pB bc k) x (padMs pB ℓ msg) ℓ, c.length = n := by
    intro c hc'
    simp only [csAt, List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact hxl
    · exact mem_chainE _ _ hel _ x (fun m hm => hms m (List.mem_of_mem_take hm)) c hc'
  rw [run_fixM_of_le]
  · rw [chainW_det n _ (eF pB bc k) (fun z _ => enc_eq_eF pB bc k z) _ x hch, PMF.pure_map,
      PMF.pure_map]
    simp only [finFE, stE, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, dataE,
      PRFMAC.dec1_encodeTuple_single, List.length_replicate]
    congr 1
    have e1 : (padMs pB ℓ msg).take ℓ = padMs pB ℓ msg := List.take_of_length_le (by omega)
    simp only [csAt]
    rw [e1, padMs, chainE_append, List.take_succ_cons, List.take_left' (by rw [length_chainE, length_chunks])]
    simp
    rfl
  · rw [stE, PRFMAC.length_two, SB]
    have h1 := length_callE_le pB k hk (padMs pB ℓ msg) (csAt (eF pB bc k) x (padMs pB ℓ msg) ℓ)
      (by rw [hcsl, Nat.add_sub_cancel, List.getD_eq_default _ _ (by omega)]; simp)
    have h2 := length_dataE pB ℓ k hk _ hmsP hms _ ha _ (by omega) hc
    omega

end EncRun

/-! ### Decryption -/

section Dec

variable (p : Cipher.Params) (pB : BlockCipher.Params) (ℓ : ℕ) (bc : Impl BlockCipher.sig)

theorem pure_inj' {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have := congrArg (fun μ : PMF α => μ.support) h
  simpa using this

/-- The decoded answer of `D`'s machine on the call word of `y`. -/
noncomputable def dF (k y : List Bool) : List Bool :=
  CTRI.outF (bc.machine BlockCipher.Alg.dec) (encodeTuple [pwB pB, k, y])

theorem dec_eq_dF (k y : List Bool) : BlockCipher.dec pB bc k y = PMF.pure (dF pB bc k y) := by
  obtain ⟨w, hw, ho⟩ := CTRI.run_outF (bc.machine BlockCipher.Alg.dec)
    (bc.deterministic BlockCipher.Alg.dec rfl) (encodeTuple [pwB pB, k, y])
  rw [BlockCipher.dec, out1_eq_map bc BlockCipher.Alg.dec rfl, show
    (BlockCipher.paramsWord pB :: [k, y]) = [pwB pB, k, y] from rfl, hw, PMF.pure_map, dF, ho]

/-- `E(k, ·)` is onto `{0,1}^n`: it is injective there (correctness) and `{0,1}^n` is finite. -/
theorem enc_surj (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (y : List Bool) (hy : y.length = pB.blockLen) :
    ∃ z, z.length = pB.blockLen ∧ eF pB bc k z = y := by
  set n := pB.blockLen
  have hel : ∀ z, z.length = n → (eF pB bc k z).length = n :=
    fun z hz => (hM_enc pB bc hC hn k hk z hz).2
  let φ : (Fin n → Bool) → (Fin n → Bool) := fun a => PRF.wordFun n (eF pB bc k (PRF.funWord a))
  have hfw : ∀ a : Fin n → Bool, PRF.funWord (φ a) = eF pB bc k (PRF.funWord a) := by
    intro a
    have h := PRF.funWord_wordFun (eF pB bc k (PRF.funWord a))
    rwa [hel _ (PRF.funWord_length a)] at h
  have hinj : Function.Injective φ := by
    intro a b hab
    have h1 : eF pB bc k (PRF.funWord a) = eF pB bc k (PRF.funWord b) := by
      rw [← hfw, ← hfw, hab]
    have ha := dec_enc pB bc hC k _ _ hk (PRF.funWord_length a) (enc_eq_eF pB bc k _)
    have hb := dec_enc pB bc hC k _ _ hk (PRF.funWord_length b) (enc_eq_eF pB bc k _)
    rw [h1, hb] at ha
    have := (pure_inj' ha)
    rw [← PRF.wordFun_funWord a, ← PRF.wordFun_funWord b, this]
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj (PRF.wordFun n y)
  refine ⟨PRF.funWord a, PRF.funWord_length a, ?_⟩
  rw [← hfw, ha]
  have h := PRF.funWord_wordFun y
  rwa [hy] at h

theorem hM_dec (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (y : List Bool) (hy : y.length = pB.blockLen) :
    (bc.machine BlockCipher.Alg.dec).run (encodeTuple [pwB pB, k, y]) =
      PMF.pure (MultiTapeTM.frame (dF pB bc k y)) ∧ (dF pB bc k y).length = pB.blockLen := by
  obtain ⟨w, hw, ho⟩ := CTRI.run_outF (bc.machine BlockCipher.Alg.dec)
    (bc.deterministic BlockCipher.Alg.dec rfl) (encodeTuple [pwB pB, k, y])
  obtain ⟨z, hz, rfl⟩ := enc_surj pB bc hC hn k hk y hy
  have hd : dF pB bc k (eF pB bc k z) = z := by
    have := dec_enc pB bc hC k z _ hk hz (enc_eq_eF pB bc k z)
    rw [dec_eq_dF] at this
    exact pure_inj' this
  have hl : (dF pB bc k (eF pB bc k z)).length = pB.blockLen := by rw [hd, hz]
  refine ⟨?_, hl⟩
  rw [hw, dF, ho]
  congr 1
  refine StreamCipher.frame_dec1 w ?_
  rw [← ho]; intro h; rw [dF] at hl; rw [h] at hl; simp at hl; omega

/-- The call words of `D` on the padded ciphertext blocks. -/
def callsD (k : List Bool) (cpad : List (List Bool)) : List (List Bool) :=
  cpad.map fun y => encodeTuple [pwB pB, k, y]

/-- The bound on the carried data `⟨x, 1^v⟩`. -/
def auxBD : ℕ := 2 * pB.blockLen + 2 * ℓ + 2

/-- The preparation of `D` on its input `⟨pw, k, x ‖ c⟩`. -/
noncomputable def prepDF (inp : List Bool) : List Bool :=
  CTRI.stW (encodeTuple [((decL inp).getD 2 []).take pB.blockLen,
      List.replicate (CTR.blocks pB.blockLen (((decL inp).getD 2 []).drop pB.blockLen)) true])
    (callsD pB ((decL inp).getD 1 []) (padMs pB ℓ (((decL inp).getD 2 []).drop pB.blockLen))) []

/-- The output of `D` from the final state: `(y₀ ⊕ x) ‖ (y₁ ⊕ c₀) ‖ …` for `v` blocks. -/
noncomputable def finDF (y : List Bool) : List Bool :=
  encodeTuple [(List.zipWith OTP.xorWord
    ((decL ((decL ((decL y).getD 1 [])).getD 2 [])).take
      ((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 1 []).length)
    (((decL ((decL ((decL y).getD 1 [])).getD 0 [])).getD 0 []) ::
      (decL ((decL ((decL y).getD 1 [])).getD 1 [])).map fun c => (decL c).getD 2 [])).flatten]

/-- **The machine of `D'`** (`n ≥ 1`). -/
noncomputable def decM (M : Machine) : Machine :=
  (fixM (inBd p pB) (prepDF pB ℓ) []).andThenLin
    (CTRI.reps ℓ (XB pB) pB.blockLen (auxBD pB ℓ) M
      (fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF []) ℓ)

/-- **The law of `D'`'s machine** (`n ≥ 1`). -/
theorem run_decM (hC : BlockCipher.Correct pB bc) (hn : 0 < pB.blockLen) (k : List Bool)
    (hk : k.length = pB.keyLen) (x c : List Bool) (hx : x.length = pB.blockLen)
    (hcL : c.length ≤ CTRI.msgMax p) (hv : CTR.blocks pB.blockLen c ≤ ℓ)
    (hL : CTR.blocks pB.blockLen c * pB.blockLen = c.length) :
    ((decM p pB ℓ (bc.machine BlockCipher.Alg.dec)).run
        (encodeTuple [Cipher.paramsWord p, k, x ++ c])).map StreamCipher.dec1 =
      decLaw pB.blockLen (BlockCipher.dec pB bc k) x c := by
  have hin : (encodeTuple [Cipher.paramsWord p, k, x ++ c]).length ≤ inBd p pB := by
    rw [PRFMAC.length_three, hk, List.length_append, hx, inBd]; omega
  obtain ⟨hmsP, hms⟩ := padMs_spec pB ℓ c hv hL
  have hch : ∀ m ∈ chunks pB.blockLen (CTR.blocks pB.blockLen c) c, m.length = pB.blockLen :=
    length_of_mem_chunks _ _ c (le_of_eq hL)
  rw [decM, Machine.run_andThenLin, run_fixM_of_le _ _ hin, PMF.pure_bind]
  simp only [prepDF, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero]
  rw [List.take_left' hx, List.drop_left' hx]
  set n := pB.blockLen
  set v := CTR.blocks n c
  set xs := callsD pB k (padMs pB ℓ c)
  set aux := encodeTuple [x, List.replicate v true]
  have hG : CTRI.Good ℓ (XB pB) (auxBD pB ℓ) aux xs := by
    refine ⟨by simp [xs, callsD, hmsP], fun w hw => ?_, ?_⟩
    · simp only [xs, callsD, List.mem_map] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      rw [PRFMAC.length_three, hk, hms y hy, XB]
    · rw [PRFMAC.length_two, hx, List.length_replicate, auxBD]; omega
  have hM : ∀ w ∈ xs, (bc.machine BlockCipher.Alg.dec).run w =
      PMF.pure (MultiTapeTM.frame (CTRI.outF (bc.machine BlockCipher.Alg.dec) w)) ∧
        (CTRI.outF (bc.machine BlockCipher.Alg.dec) w).length = n := by
    intro w hw
    simp only [xs, callsD, List.mem_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact hM_dec pB bc hC hn k hk y (hms y hy)
  have h0 : CTRI.stW aux xs [] =
      CTRI.stW aux xs ((xs.take 0).map (CTRI.outF (bc.machine BlockCipher.Alg.dec))) := by simp
  rw [h0, CTRI.run_reps ℓ (XB pB) n (auxBD pB ℓ) _ _ _ aux xs hG hM ℓ 0
    (by simp [xs, callsD, hmsP]), run_fixM_of_le _ _ (CTRI.length_stW_le _ _ _ _ _ _ _ hG
      (by simp) (fun y hy => by
        simp only [List.mem_map] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        exact (hM w hw).2)), PMF.pure_map, decLaw,
    decChain_det n _ (dF pB bc k) (fun y _ => dec_eq_dF pB bc k y) _ x hch]
  simp only [finDF, CTRI.stW, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ,
    PRFMAC.dec1_encodeTuple_single, List.length_replicate, aux]
  congr 2
  have e1 : (xs.map (CTRI.outF (bc.machine BlockCipher.Alg.dec))).take v =
      (chunks n v c).map (dF pB bc k) := by
    simp only [xs, callsD, padMs, List.map_append, List.map_map]
    rw [List.take_left' (by simp [length_chunks]; rfl)]
    rfl
  have e2 : xs.map (fun w => (decL w).getD 2 []) = padMs pB ℓ c := by
    simp [xs, callsD, Function.comp_def]
  rw [e1, e2, padMs, ← List.cons_append, zipWith_append_right]
  simp only [List.length_map, List.length_cons, length_chunks]
  exact Nat.le_succ _

end Dec

/-! ### The implementation -/

section Impl

variable (p : Cipher.Params) (pB : BlockCipher.Params) (ℓ : ℕ)

/-- `E'` for `n = 0`: the empty ciphertext. -/
noncomputable def E0 : Machine := fixM (inBd p pB) (fun _ => encodeTuple [[]]) []

/-- `D'` for `n = 0`: the empty message. -/
noncomputable def D0 : Machine := fixM (inBd p pB) (fun _ => encodeTuple [[]]) []

/-- **CBC mode with a random IV over the block cipher `bc`, as an implementation.** -/
noncomputable def cbcImpl (bc : Impl BlockCipher.sig) : Impl Cipher.sig where
  machine a := if a = Cipher.Alg.enc then
      (if pB.blockLen = 0 then E0 p pB else encM p pB ℓ (bc.machine BlockCipher.Alg.enc))
    else (if pB.blockLen = 0 then D0 p pB else decM p pB ℓ (bc.machine BlockCipher.Alg.dec))
  deterministic a ha := by
    have hdD := bc.deterministic BlockCipher.Alg.dec rfl
    by_cases h : a = Cipher.Alg.enc
    · subst h; simp [Cipher.sig] at ha
    · simp only [if_neg h]
      split_ifs
      · exact deterministic_fixM _ _ _
      · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
          (CTRI.deterministic_reps _ _ _ _ _ _ hdD (deterministic_fixM _ _ _) _)

variable (bc : Impl BlockCipher.sig)

theorem machine_enc :
    (cbcImpl p pB ℓ bc).machine Cipher.Alg.enc =
      if pB.blockLen = 0 then E0 p pB else encM p pB ℓ (bc.machine BlockCipher.Alg.enc) := by
  simp [cbcImpl]

theorem machine_dec :
    (cbcImpl p pB ℓ bc).machine Cipher.Alg.dec =
      if pB.blockLen = 0 then D0 p pB else decM p pB ℓ (bc.machine BlockCipher.Alg.dec) := by
  simp [cbcImpl, Cipher.Alg.enc, Cipher.Alg.dec]

/-- **The laws of CBC mode**: `cbcImpl` has the laws `IsCBCImpl` for every correct block cipher,
for parameters whose messages are at most `ℓ` whole blocks. -/
theorem isCBCImpl_cbcImpl (hC : BlockCipher.Correct pB bc) (hkey : p.keyLen = pB.keyLen)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg * pB.blockLen = msg.length) :
    IsCBCImpl p pB bc (cbcImpl p pB ℓ bc) := by
  intro k hk
  have hk' : k.length = pB.keyLen := hk.trans hkey
  refine ⟨fun msg hM => ?_, fun x c hx hc => ?_⟩
  · unfold Cipher.enc
    rw [out1_eq_map _ Cipher.Alg.enc rfl, machine_enc,
      show Cipher.paramsWord p :: [k, msg] = [Cipher.paramsWord p, k, msg] from rfl]
    by_cases hn0 : pB.blockLen = 0
    · have hml : msg = [] := by
        have := hmsg msg hM; rw [hn0, Nat.mul_zero] at this
        exact List.eq_nil_of_length_eq_zero this.symm
      have hin : (encodeTuple [Cipher.paramsWord p, k, msg]).length ≤ inBd p pB := by
        rw [PRFMAC.length_three, hk', hml, inBd]; simp
      rw [if_pos hn0, E0, run_fixM_of_le _ _ hin, PMF.pure_map, PRFMAC.dec1_encodeTuple_single,
        encLaw, hn0, hml]
      simp [CTR.blocks, chunks, chainW, uniformWord]
    · rw [if_neg hn0]
      exact run_encM p pB ℓ bc hC (Nat.pos_of_ne_zero hn0) k hk' msg (CTRI.le_msgMax p hM)
        (hv msg hM) (hmsg msg hM)
  · unfold Cipher.dec
    rw [out1_eq_map _ Cipher.Alg.dec rfl, machine_dec,
      show Cipher.paramsWord p :: [k, x ++ c] = [Cipher.paramsWord p, k, x ++ c] from rfl]
    by_cases hn0 : pB.blockLen = 0
    · have hcl : c = [] := by
        have := hmsg c hc; rw [hn0, Nat.mul_zero] at this
        exact List.eq_nil_of_length_eq_zero this.symm
      have hin : (encodeTuple [Cipher.paramsWord p, k, x ++ c]).length ≤ inBd p pB := by
        rw [PRFMAC.length_three, hk', hcl, inBd, List.append_nil, hx]; omega
      rw [if_pos hn0, D0, run_fixM_of_le _ _ hin, PMF.pure_map, PRFMAC.dec1_encodeTuple_single,
        decLaw, hn0, hcl]
      simp [CTR.blocks, chunks, decChain]
    · rw [if_neg hn0]
      exact run_decM p pB ℓ bc hC (Nat.pos_of_ne_zero hn0) k hk' x c hx (CTRI.le_msgMax p hc)
        (hv c hc) (hmsg c hc)

/-- The cost factor of CBC mode: depends only on the parameters and `ℓ`. -/
noncomputable def cbcK : ℕ :=
  500000 * (randM (inBd p pB) pB.blockLen (sampFE pB ℓ) []).cost *
      ((500000 * blockGK (SB pB ℓ) (fixM (SB pB ℓ) (stepFE pB) [])) ^ ℓ *
        (fixM (SB pB ℓ) finFE []).cost) +
    500000 * (fixM (inBd p pB) (prepDF pB ℓ) []).cost *
      ((500000 * CTRI.blockK ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) ^ ℓ *
        (fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF []).cost) +
    (E0 p pB).cost + (D0 p pB).cost

/-- **The cost of CBC mode**: `≤ cbcK · BlockCipher.cost(bc)^ℓ`. -/
theorem cost_cbcImpl_le :
    Cipher.cost (cbcImpl p pB ℓ bc) ≤ cbcK p pB ℓ * BlockCipher.cost bc ^ ℓ := by
  set ME := bc.machine BlockCipher.Alg.enc
  set MD := bc.machine BlockCipher.Alg.dec
  set C := BlockCipher.cost bc
  have hEC : ME.cost ≤ C := by
    simp only [ME, C, BlockCipher.cost, Machine.cost]; omega
  have hDC : MD.cost ≤ C := by
    simp only [MD, C, BlockCipher.cost, Machine.cost]; omega
  have hX : 1 ≤ C ^ ℓ := Nat.one_le_pow _ _ (lt_of_lt_of_le ME.one_le_cost hEC)
  have hc : Cipher.cost (cbcImpl p pB ℓ bc) = ((cbcImpl p pB ℓ bc).machine Cipher.Alg.enc).cost +
      ((cbcImpl p pB ℓ bc).machine Cipher.Alg.dec).cost := by
    unfold Cipher.cost Machine.cost; ring
  rw [hc, machine_enc, machine_dec]
  set R := randM (inBd p pB) pB.blockLen (sampFE pB ℓ) []
  set BE := 500000 * blockGK (SB pB ℓ) (fixM (SB pB ℓ) (stepFE pB) [])
  set FE := fixM (SB pB ℓ) finFE []
  set P := fixM (inBd p pB) (prepDF pB ℓ) []
  set BD := 500000 * CTRI.blockK ℓ (XB pB) pB.blockLen (auxBD pB ℓ)
  set FD := fixM (CTRI.stBound ℓ (XB pB) pB.blockLen (auxBD pB ℓ)) finDF []
  have hE : (if pB.blockLen = 0 then E0 p pB else encM p pB ℓ ME).cost ≤
      (500000 * R.cost * (BE ^ ℓ * FE.cost) + (E0 p pB).cost) * C ^ ℓ := by
    split_ifs
    · exact (Nat.le_mul_of_pos_right _ hX).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 := Machine.cost_andThenLin_le_mul R
        (repsG (SB pB ℓ) ME (fixM (SB pB ℓ) (stepFE pB) []) FE ℓ)
      have h2 := cost_repsG_le (SB pB ℓ) ME (fixM (SB pB ℓ) (stepFE pB) []) FE ℓ
      have h3 : ME.cost ^ ℓ ≤ C ^ ℓ := Nat.pow_le_pow_left hEC ℓ
      calc (encM p pB ℓ ME).cost ≤ 500000 * R.cost *
            (repsG (SB pB ℓ) ME (fixM (SB pB ℓ) (stepFE pB) []) FE ℓ).cost := h1
        _ ≤ 500000 * R.cost * (BE ^ ℓ * C ^ ℓ * FE.cost) := by
            gcongr; exact h2.trans (by gcongr)
        _ ≤ _ := by nlinarith
  have hD : (if pB.blockLen = 0 then D0 p pB else decM p pB ℓ MD).cost ≤
      (500000 * P.cost * (BD ^ ℓ * FD.cost) + (D0 p pB).cost) * C ^ ℓ := by
    split_ifs
    · exact (Nat.le_mul_of_pos_right _ hX).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 := Machine.cost_andThenLin_le_mul P
        (CTRI.reps ℓ (XB pB) pB.blockLen (auxBD pB ℓ) MD FD ℓ)
      have h2 := CTRI.cost_reps_le ℓ (XB pB) pB.blockLen (auxBD pB ℓ) MD FD ℓ
      have h3 : MD.cost ^ ℓ ≤ C ^ ℓ := Nat.pow_le_pow_left hDC ℓ
      calc (decM p pB ℓ MD).cost ≤ 500000 * P.cost *
            (CTRI.reps ℓ (XB pB) pB.blockLen (auxBD pB ℓ) MD FD ℓ).cost := h1
        _ ≤ 500000 * P.cost * (BD ^ ℓ * C ^ ℓ * FD.cost) := by
            gcongr; exact h2.trans (by gcongr)
        _ ≤ _ := by nlinarith
  calc _ ≤ _ := Nat.add_le_add hE hD
    _ = cbcK p pB ℓ * C ^ ℓ := by unfold cbcK; ring

end Impl

end Foundations.CBCI
