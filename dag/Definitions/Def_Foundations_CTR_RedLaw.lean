import Definitions.Def_Foundations_CTR_RedMain

/-!
# The law of the counter-mode reduction's handler routine

Against the PRF challenger answering with a deterministic function `g : {0,1}^n → {0,1}^m`
(`PRF.evalOracle n g`, `PRFMAC.DetFun n m g`), the program `mainF` of the handler routine
(`Def_Foundations_CTR_RedMain`) on the store of a query `q` is the counter-mode challenger of
Experiment `b` built on `g` (`law_main`):

* `law_rounds`: `k` rounds from the view with `r ≤ k` blocks left, counter `x + j` and pad `pad`
  give, for the pad `P` of `padW n g x j r`, the view with nothing left, counter `x + j + r` and
  pad `pad ++ P` (each round queries `g` at the counter, `x + j`, …);
* `law_main`: stage B draws `x`, the rounds compute `padW n g x 0 v` (`v` the blocks of `m_b`) and
  the answer is `encodeTuple [x, m_b ⊕ pad]`, which is `encLaw n m g m_b`; malformed queries get
  the empty word.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Foundations.CTRR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.CTR

section Law

variable (p : Cipher.Params) (b : Bool) (n m ℓ : ℕ) (g : List Bool → PMF (List Bool))

theorem runWith_vF {τ : Type} (O : Fin 1 × List Bool → StateT τ PMF (List Bool)) (P : Prog 42)
    (hP : P.CoinFree) (q : List Bool) (v : Fin 42 → List Bool) (u : τ) :
    ProbOracleComp.runWith O (vF P (G Mc0 q v)) u = PMF.pure (G Mc0 q (run P v), u) := by
  rw [vF, ProbOracleComp.runWith_sample, eval_viewCF _ hP, PMF.pure_map]

/-- **One round with blocks left**: the query at the counter `x + j`, answered `y = g(x + j)`. -/
theorem law_round_cons (hg : PRFMAC.DetFun n m g) (q msg rem x : List Bool) (j : ℕ)
    (pad : List Bool) (hrem : rem ≠ []) (u : Unit) :
    ∃ y, y.length = m ∧ g (ctrW n x j) = PMF.pure y ∧
      ProbOracleComp.runWith (PRF.evalOracle n g) (roundF p n m (G Mc0 q (VR n msg rem x j pad))) u =
        PMF.pure (G Mc0 q (VR n msg (rem.drop m) x (j + 1) (pad ++ y)), u) := by
  obtain ⟨y, hy, hgy⟩ := hg (ctrW n x j) (length_ctrW n x j)
  refine ⟨y, hy, hgy, ?_⟩
  have hc := Nc_ge p n m
  rw [roundF, ProbOracleComp.runWith_bind, runWith_vF _ _ (cf_prepP n m _),
    run_prepP_cons n m _ msg rem x j pad hrem (by omega), PMF.pure_bind]
  dsimp only
  rw [if_neg (by simp [VP])]
  rw [ProbOracleComp.runWith_bind, qF, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  have hQ : Qc (G Mc0 q (VP n m msg rem x j pad)) = ctrW n x j := by
    simp [Qc, VP, VR_apply]
  rw [hQ]
  simp only [PRF.evalOracle, length_ctrW, if_true, hgy, PMF.pure_map, PMF.pure_bind]
  simp only [Prod.map_apply, id]
  rw [eQ_out, update_G, runWith_vF _ _ (cf_postP m), run_postP]
  simp [List.take_of_length_le (le_of_eq hy)]

/-- One round with nothing left: nothing happens. -/
theorem law_round_nil (q msg x : List Bool) (j : ℕ) (pad : List Bool) (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle n g) (roundF p n m (G Mc0 q (VR n msg [] x j pad))) u =
      PMF.pure (G Mc0 q (VR n msg [] x j pad), u) := by
  rw [roundF, ProbOracleComp.runWith_bind, runWith_vF _ _ (cf_prepP n m _), run_prepP_nil,
    PMF.pure_bind]
  dsimp only
  rw [if_pos (by simp [VR_apply]), runWith_vF _ _ (cf_nop' _), run_nop]

/-- **The rounds**: `k` rounds with `r ≤ k` blocks left compute `padW n g x j r`. -/
theorem law_rounds (hg : PRFMAC.DetFun n m g) (q msg x : List Bool) :
    ∀ (k r : ℕ) (rem : List Bool) (j : ℕ) (pad : List Bool), r ≤ k → rem.length = r * m →
      (m = 0 → r = 0) → ∀ u : Unit,
      ProbOracleComp.runWith (PRF.evalOracle n g)
          (repF (roundF p n m) (vF (Prog.nop (2 : Fin 42))) k (G Mc0 q (VR n msg rem x j pad))) u =
        (padW n g (x) j r).map fun P => (G Mc0 q (VR n msg [] x (j + r) (pad ++ P)), u)
  | 0, r, rem, j, pad, hr, hl, _, u => by
    have hr0 : r = 0 := by omega
    subst hr0
    have : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    rw [repF, runWith_vF _ _ (cf_nop' _), run_nop, padW, PMF.pure_map]
    simp
  | k + 1, r, rem, j, pad, hr, hl, hm, u => by
    rw [repF, ProbOracleComp.runWith_bind]
    rcases r with _ | r
    · have : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst this
      rw [law_round_nil, PMF.pure_bind]
      exact law_rounds hg q msg x k 0 [] j pad (by omega) hl (fun _ => rfl) u
    · have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exact absurd (hm h0) (by omega)
        · exact h0
      have hrem : rem ≠ [] := by
        intro h; rw [h] at hl; simp at hl; rcases hl with h | h <;> omega
      obtain ⟨y, hy, hgy, hR⟩ := law_round_cons p n m g hg q msg rem x j pad hrem u
      rw [hR, PMF.pure_bind]
      dsimp only
      rw [law_rounds hg q msg x k r (rem.drop m) (j + 1) (pad ++ y) (by omega)
        (by rw [List.length_drop, hl]; rw [Nat.succ_mul]; omega) (fun h => by omega) u]
      rw [padW, hgy, PMF.pure_bind, PMF.map_comp]
      congr 1
      funext P
      simp [Function.comp_apply, List.append_assoc, show j + 1 + r = j + (r + 1) by omega]


/-- **The law of the handler routine**: on the store of the query `q`, against the PRF challenger
of a deterministic `g`, the counter-mode challenger of Experiment `b` built on `g`. -/
theorem law_main (hg : PRFMAC.DetFun n m g)
    (hv : ∀ msg, Cipher.IsMsg p msg → blocks m msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks m msg * m = msg.length) (q : List Bool) (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle n g) (mainF p b n m ℓ (G Mc0 q (lv [] [true]))) u =
      (CPACipher.cpaOracle p (encLaw n m g) b (0, q) u).map
        fun r => (G Mc0 q (lv r.1 [true]), r.2) := by
  rw [mainF]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rw [eT_out, eT_in, G_zero, update_G, show Function.update (lv [] [true]) 39
      (q.take (Lq p.msgLens + 1)) = W1 p q from rfl,
    runWith_vF _ _ (cf_stA _ _ _ _), run_W1, PMF.pure_bind]
  dsimp only
  simp only [G_eW, W2_29]
  rcases hl : CPACipher.lorPair p b q with _ | msg
  · have hf := lorPair_none p hl
    simp only [hf, EtMM.flagW, Bool.false_eq_true, ↓reduceIte]
    rw [runWith_vF _ _ (cf_nop' _), run_nop, W2_false p q hf]
    simp [CPACipher.cpaOracle, hl]
  · have ht : (CPACipher.lorPair p false q).isSome = true := by
      rw [← lorPair_isSome p b q, hl]; rfl
    simp only [ht, EtMM.flagW, ↓reduceIte, reduceCtorEq]
    obtain ⟨m₀, m₁, -, h0, h1, hmb⟩ := lorPair_some p hl
    have hmM : Cipher.IsMsg p msg := by rw [hmb]; cases b <;> assumption
    have hmL := le_maxL _ hmM
    have hc := Nc_ge p n m
    have hL := maxL_le_Lq p
    simp only [ProbOracleComp.runWith_bind]
    rw [vF, ProbOracleComp.runWith_sample, eval_view, law_W2 p b n m q msg hl]
    simp only [CPACipher.cpaOracle, hl, encLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    rw [PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro x hx
    have hxl : x.length = n := BitString.length_of_mem_support_uniformList hx
    simp only [Function.comp_apply]
    rw [law_rounds p n m g hg q msg x ℓ (blocks m msg) msg 0 [] (hv msg hmM) (hmsg msg hmM).symm
      (fun h => by subst h; simp [blocks]) u]
    rw [PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext P
    simp only [Function.comp_apply]
    rw [runWith_vF _ _ (cf_finP _), run_finP n _ msg [] x _ _ (by omega) (by omega)]
    rfl

end Law

end Foundations.CTRR
