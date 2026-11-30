import Definitions.Def_Foundations_CBC_RedMain
import Definitions.Def_Foundations_CTR_RedLaw

/-!
# The law of the CBC reduction's handler routine

Against the block-cipher challenger answering with a deterministic function
`g : {0,1}^n → {0,1}^n` (`PRF.evalOracle n g`, `PRFMAC.DetFun n n g`), the program `mainF` of the
handler routine (`Def_Foundations_CBC_RedMain`) on the store of a query `q` is the CBC challenger
of Experiment `b` built on `g` (`law_main`):

* `law_rounds`: `k` rounds, then the answer, from the view with `r ≤ k` blocks `rem` left,
  chaining value `c` and ciphertext `pad` so far give `pad ++ P` for `P` of
  `CBC.chainW g c (chunks n r rem)` (each round queries `g` at `rem[j] ⊕ c_j`);
* `law_main`: stage B draws `c₀`, the rounds and the answer give `c₀ ‖ chainW g c₀ m_b`, which is
  `CBC.encLaw n g m_b`; malformed queries get the empty word.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Foundations.CBCR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.CTRR

section Law

variable (p : Cipher.Params) (b : Bool) (n ℓ : ℕ) (g : List Bool → PMF (List Bool))

/-- **One round with blocks left**: the query `rem[0..n) ⊕ c`, answered `y = g(rem[0..n) ⊕ c)`. -/
theorem law_round_cons (hg : PRFMAC.DetFun n n g) (q msg rem c pad : List Bool)
    (hrem : rem ≠ []) (hl : n ≤ rem.length) (u : Unit) :
    ∃ y, y.length = n ∧ g (qW n rem c) = PMF.pure y ∧
      ProbOracleComp.runWith (PRF.evalOracle n g) (roundF p n (G Mc0 q (VR msg rem c pad))) u =
        PMF.pure (G Mc0 q (VR msg (rem.drop n) y (pad ++ y)), u) := by
  have hqn : (qW n rem c).length = n := by rw [length_qW]; omega
  obtain ⟨y, hy, hgy⟩ := hg (qW n rem c) hqn
  refine ⟨y, hy, hgy, ?_⟩
  have hc := CTRR.Nc_ge p n n
  rw [roundF, ProbOracleComp.runWith_bind, runWith_vF _ _ (cf_prepP n _),
    run_prepP_cons n _ msg rem c pad hrem (by omega), PMF.pure_bind]
  dsimp only
  rw [if_neg (by simp [VP])]
  rw [ProbOracleComp.runWith_bind, qF, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  have hQ : Qc n (G Mc0 q (VP n msg rem c pad)) = qW n rem c := by
    simp [Qc, VP, VR_apply]
  rw [hQ]
  simp only [PRF.evalOracle, hqn, if_true, hgy, PMF.pure_map, PMF.pure_bind]
  simp only [Prod.map_apply, id]
  rw [eQ_out, update_G, runWith_vF _ _ (cf_postP n), run_postP]
  simp [List.take_of_length_le (le_of_eq hy)]

/-- One round with nothing left: nothing happens. -/
theorem law_round_nil (q msg c pad : List Bool) (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle n g) (roundF p n (G Mc0 q (VR msg [] c pad))) u =
      PMF.pure (G Mc0 q (VR msg [] c pad), u) := by
  rw [roundF, ProbOracleComp.runWith_bind, runWith_vF _ _ (cf_prepP n _), run_prepP_nil,
    PMF.pure_bind]
  dsimp only
  rw [if_pos (by simp [VR_apply]), runWith_vF _ _ (cf_nop' _), run_nop]

/-- **The rounds and the answer**: `k` rounds with `r ≤ k` blocks left, then the answer, give the
ciphertext so far followed by the CBC chain of `g` from `c` along the remaining blocks. -/
theorem law_rounds (hg : PRFMAC.DetFun n n g) (q msg : List Bool) :
    ∀ (k r : ℕ) (rem c pad : List Bool), r ≤ k → rem.length = r * n →
      (n = 0 → r = 0) → ∀ u : Unit,
      (ProbOracleComp.runWith (PRF.evalOracle n g)
          (repF (roundF p n) (vF (Prog.nop (2 : Fin 42))) k (G Mc0 q (VR msg rem c pad))) u).bind
        (fun x => ProbOracleComp.runWith (PRF.evalOracle n g) (vF finP x.1) x.2) =
        (CBC.chainW g c (CBC.chunks n r rem)).map fun P => (G Mc0 q (lv (pad ++ P) [true]), u)
  | 0, r, rem, c, pad, hr, hl, _, u => by
    have hr0 : r = 0 := by omega
    subst hr0
    have : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    rw [repF, runWith_vF _ _ (cf_nop' _), run_nop, PMF.pure_bind]
    dsimp only
    rw [runWith_vF _ _ cf_finP, run_finP]
    simp [CBC.chunks, CBC.chainW]
  | k + 1, r, rem, c, pad, hr, hl, hm, u => by
    rw [repF, ProbOracleComp.runWith_bind, PMF.bind_bind]
    rcases r with _ | r
    · have : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst this
      rw [law_round_nil, PMF.pure_bind]
      exact law_rounds hg q msg k 0 [] c pad (by omega) hl (fun _ => rfl) u
    · have hmpos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact absurd (hm h0) (by omega)
        · exact h0
      have hrem : rem ≠ [] := by
        intro h; rw [h] at hl; simp at hl; rcases hl with h | h <;> omega
      have hnl : n ≤ rem.length := by rw [hl, Nat.succ_mul]; omega
      obtain ⟨y, hy, hgy, hR⟩ := law_round_cons p n g hg q msg rem c pad hrem hnl u
      rw [hR, PMF.pure_bind]
      dsimp only
      rw [law_rounds hg q msg k r (rem.drop n) y (pad ++ y) (by omega)
        (by rw [List.length_drop, hl]; rw [Nat.succ_mul]; omega) (fun h => by omega) u]
      rw [CBC.chunks, CBC.chainW, show OTP.xorWord (rem.take n) c = qW n rem c from rfl, hgy,
        PMF.pure_bind, PMF.map_comp]
      congr 1
      funext P
      simp [Function.comp_apply, List.append_assoc]

/-- **The law of the handler routine**: on the store of the query `q`, against the block-cipher
challenger of a deterministic `g`, the CBC challenger of Experiment `b` built on `g`. -/
theorem law_main (hg : PRFMAC.DetFun n n g)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg * n = msg.length) (q : List Bool)
    (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle n g) (mainF p b n ℓ (G Mc0 q (lv [] [true]))) u =
      (CPACipher.cpaOracle p (CBC.encLaw n g) b (0, q) u).map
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
    rw [runWith_vF _ _ (cf_nop' _), run_nop, CTRR.W2_false p q hf]
    simp [CPACipher.cpaOracle, hl]
  · have ht : (CPACipher.lorPair p false q).isSome = true := by
      rw [← lorPair_isSome p b q, hl]; rfl
    simp only [ht, EtMM.flagW, ↓reduceIte, reduceCtorEq]
    obtain ⟨m₀, m₁, -, h0, h1, hmb⟩ := lorPair_some p hl
    have hmM : Cipher.IsMsg p msg := by rw [hmb]; cases b <;> assumption
    simp only [ProbOracleComp.runWith_bind]
    rw [PMF.bind_bind, vF, ProbOracleComp.runWith_sample, eval_view, law_W2 p b n q msg hl]
    simp only [CPACipher.cpaOracle, hl, CBC.encLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    apply Probability.PMF.bind_congr_on_support
    intro x hx
    simp only [Function.comp_apply]
    rw [law_rounds p n g hg q msg ℓ (CTR.blocks n msg) msg x x (hv msg hmM) (hmsg msg hmM).symm
      (fun h => by subst h; simp [CTR.blocks]) u]
    rfl

end Law

end Foundations.CBCR
