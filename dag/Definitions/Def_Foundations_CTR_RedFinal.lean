import Definitions.Def_Foundations_CTR_RedLaw

/-!
# The PRF adversaries `B₀, B₁` of Theorem 5.3 (randomized counter mode) as explicit machines

Boneh–Shoup (v0.6), Theorem 5.3, proof (pp. 191–193): from a CPA adversary `A` against counter
mode, the PRF adversary `B_b` (the book's `B` for the fixed bit `b`) runs `A` on the cipher's
parameter word and answers each query `(m₀, m₁)` by drawing `x ←R {0,1}^n`, querying its own
challenger at `x, x + 1, …, x + v − 1` (`v` the blocks of `m_b`) and answering
`(x, m_b ⊕ f(x) ‖ … ‖ f(x + v − 1))`; malformed queries get the empty word.

`machB A = fwdMachine Hf (A.fixInput w₀) [1] Q L` (`Def_Foundations_InlineForward`; the core's
`Machine.fixInput` runs `A` on `w₀ = Cipher.paramsWord p` whatever `B_b`'s input): the only handler
routine is `mainM` (`Def_Foundations_CTR_RedMain`), whose handler state is the constant `[1]`.

* **`reductionLaw_machB`**: `machB A` has the law `CTR.ReductionLaw` (for every deterministic
  function `g` of the PRF challenger, `B_b` against `g` outputs as `A` against the counter-mode
  challenger built on `g`), for parameters whose messages are at most `ℓ` whole blocks.
* **`cost_machB_le`**: `cost (machB A) ≤ RB · cost A` with
  `RB = fwdFactor0 Hf Q L 1 · wsFactor 1 · fixFactor |w₀|`, which depends on the parameters only
  (the handler routine has `ℓ` unrolled rounds; its size and clock grow with `ℓ`, `n`, `m` and the
  message lengths, not with `A`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Foundations.CTRR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.CTR

section Final

variable (p : Cipher.Params) (b : Bool) (n m ℓ : ℕ)

/-- **The handler routine** of `B_b`. -/
noncomputable def HfR : Fin 1 → Relay.FwdRoutine (42 + mTapes Mc0 + 3) 1 := fun _ =>
  fwdF (mainM p b n m ℓ) (tMain p b n m ℓ)

/-- The bound of the answers. -/
def LR : ℕ := 2 * n + 2 * maxL p.msgLens + 2

/-- **`B_b`.** -/
noncomputable def machB (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfR p b n m ℓ) (A.fixInput (Cipher.paramsWord p)) [true]
    (tMain p b n m ℓ) (LR p n)

/-- The factor of the cost of `B_b`. -/
noncomputable def RB : ℕ :=
  InlineFwd.fwdFactor0 (HfR p b n m ℓ) (tMain p b n m ℓ) (LR p n) 1 * InlineFwd.wsFactor 1 *
    fixFactor (Cipher.paramsWord p).length

/-- **The cost of `B_b`**: at most `RB · cost A`, `RB` independent of `A`. -/
theorem cost_machB_le (A : Machine 1) : (machB p b n m ℓ A).cost ≤ RB p b n m ℓ * A.cost := by
  have h1 := InlineFwd.cost_fwdMachine_le (HfR p b n m ℓ) (A.fixInput (Cipher.paramsWord p))
    [true] (tMain p b n m ℓ) (LR p n)
  have h2 := A.cost_fixInput_le (Cipher.paramsWord p)
  unfold machB RB
  calc _ ≤ _ := h1
    _ ≤ (InlineFwd.fwdFactor0 (HfR p b n m ℓ) (tMain p b n m ℓ) (LR p n) [true].length *
          InlineFwd.wsFactor [true].length) * (fixFactor (Cipher.paramsWord p).length * A.cost) :=
        Nat.mul_le_mul_left _ h2
    _ = _ := by simp only [List.length_singleton]; ring

/-- **The joint oracle** of `B_b` against a function `g`: the counter-mode challenger of
Experiment `b` built on `g` (the handler state is trivial). -/
noncomputable def OjR (g : List Bool → PMF (List Bool)) :
    Fin 1 × List Bool → StateT (Unit × Unit) PMF (List Bool) := fun qq st =>
  (CPACipher.cpaOracle p (encLaw n m g) b qq st.2).map fun r => (r.1, ((), r.2))

theorem hH_R (g : List Bool → PMF (List Bool)) (hg : PRFMAC.DetFun n m g)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks m msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks m msg * m = msg.length)
    (o : Fin 1) (q : List Bool) (s : Unit) :
    Relay.FwdRuns (PRF.evalOracle n g) (HfR p b n m ℓ o) (Inline.layout q [] ((fun _ => [true]) s))
      (fun t => (OjR p b n m g (o, q) (s, t)).map
        fun r => (Inline.layout q r.1 ((fun _ : Unit => [true]) r.2.1), r.2.2)) := by
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho
  simp only [layout_G (Mc := Mc0)]
  have h := fwdRuns_of_sruns (PRF.evalOracle n g) _ _ (sruns_main p b n m ℓ hmsg)
    (G Mc0 q (lv [] [true])) ⟨q, rfl⟩
  have e : (fun u => ProbOracleComp.runWith (PRF.evalOracle n g)
      (mainF p b n m ℓ (G Mc0 q (lv [] [true]))) u) =
      fun t => (OjR p b n m g (0, q) (s, t)).map
        fun r => (G Mc0 q (lv r.1 [true]), r.2.2) := by
    funext t
    rw [law_main p b n m ℓ g hg hv hmsg q t, OjR, PMF.map_comp]
    rfl
  rw [e] at h
  exact h

theorem hInv_R (g : List Bool → PMF (List Bool)) (o : Fin 1) (q : List Bool) (s t : Unit) :
    ∀ r ∈ (OjR p b n m g (o, q) (s, t)).support, True ∧ r.1.length ≤ LR p n := by
  intro r hr
  refine ⟨trivial, ?_⟩
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  unfold CPACipher.cpaOracle at hr'
  unfold LR
  rcases hl : CPACipher.lorPair p b (o, q).2 with _ | msg
  · rw [hl, PMF.mem_support_pure_iff] at hr'; subst hr'; simp
  · rw [hl] at hr'
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr'
    obtain ⟨m₀, m₁, -, h0, h1, hmb⟩ := lorPair_some p hl
    have hmM : Cipher.IsMsg p msg := by rw [hmb]; cases b <;> assumption
    have hmL := le_maxL _ hmM
    simp only [encLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hc
    obtain ⟨x, hx, pad, -, rfl⟩ := hc
    have hxl : x.length = n := BitString.length_of_mem_support_uniformList hx
    simp only [ElGamalR.length_encodeTuple, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, OTP.length_xorWord, hxl]
    omega

/-- **`B_b` has the reduction law** of Theorem 5.3, for parameters whose messages are at most
`ℓ` whole blocks of `m` bits. -/
theorem reductionLaw_machB (pF : PRF.Params) (hn : pF.inLen = n) (hm : pF.outLen = m)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks m msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks m msg * m = msg.length) (A : Machine 1) :
    ReductionLaw p pF A b (machB p b n m ℓ A) := by
  subst hn hm
  intro g hg
  set O' := PRF.evalOracle pF.inLen g
  have hrun : (machB p b pF.inLen pF.outLen ℓ A).runWith O' (PRF.paramsWord pF) () =
      A.runWith (CPACipher.cpaOracle p (encLaw pF.inLen pF.outLen g) b) (Cipher.paramsWord p) () := by
    unfold machB
    rw [InlineFwd.runWith_fwdMachine (HfR p b pF.inLen pF.outLen ℓ)
      (A.fixInput (Cipher.paramsWord p)) [true] (tMain p b pF.inLen pF.outLen ℓ) (LR p pF.inLen) O'
      (fun _ : Unit => [true]) (fun _ => True) (OjR p b pF.inLen pF.outLen g) (fun o => le_rfl)
      (fun o q s _ _ => hH_R p b pF.inLen pF.outLen ℓ g hg hv hmsg o q s)
      (fun o q s t _ _ => hInv_R p b pF.inLen pF.outLen g o q s t) () trivial rfl,
      Machine.runWith_fixInput]
    have hst := Relay.runWith_stateMap
      (CPACipher.cpaOracle p (encLaw pF.inLen pF.outLen g) b) (OjR p b pF.inLen pF.outLen g)
      (fun u => ((), u)) (fun q u => rfl)
      (A.machine.runOracle A.time (Cipher.paramsWord p)) ()
    unfold Machine.runWith
    rw [hst, PMF.map_comp]
    exact PMF.map_id _
  rw [hrun]

end Final

end Foundations.CTRR
