import Definitions.Def_Foundations_CramerShoup_Game0

/-!
# The Cramer–Shoup scheme `E_CS`: the bound of Theorem 12.9 (1CCA advantage, law level)

Boneh–Shoup (v0.6), Theorem 12.9 (p. 489) and its proof (p. 489–493), assembled from the hops of
`Def_Foundations_CramerShoup_Hops`, `_Reductions` and `_Game0`, for an implementation with the
laws of `E_CS` (`Def_Foundations_Impl_CramerShoup`) whose exponent sampler `D` is at most `c` times
uniform on `Z_q` (e.g. `NumberKit.expSampler q t` with `c = 1 + q/2^t`).

**The two information-theoretic steps are premises** (theorem nodes
`Foundations.CramerShoup.rejectBound` and `Foundations.CramerShoup.hideClose`):

* `RejectBound C` ((12.27), from Lemma 12.8, universal₂ projective hashing): in Game 5 (rules
  `dqL`), the probability that some decryption query off `L_u`, without a collision, passes the
  check `ẑ' = f'(v̂, ŵ, ρ̂)` (the flag `badL`, the event `Z₅`) is at most `c⁴ · T/q`, where
  `T = A.time` bounds the number of decryption queries; the factor `c⁴` accounts for
  `σ₁, τ₁, σ₂, τ₂ ← D` (exactly `Q_d/q` for uniform exponents).
* `HideClose C` ((12.28), from Lemma 12.6, universal projective hashing): replacing
  `k ← H(v, f(v, w))` by `k ← H(v, g^δ)`, `δ ←R Z_q` (Game 5 → Game 6) moves `Pr[b̂ = 1]` by at most
  `2 (c² − 1)` (`0` for uniform `σ, τ`).

**The chain for a fixed bit `b`** (`bit_chain`), from Experiment `b` (`PKE.ccaExp … true b`) to
the 1CCA experiment `b` of the cipher adversary `B_s`:

| step | bound |
| --- | --- |
| Game 0 = Game 1 (`outputsOne_real`) | `0` |
| `α, β ← D` → uniform | `2 (c − 1)` |
| Game 1 → Game 2 (DDH, `ddhReal_accept`, `ddhIdeal_accept`) | `|DDHadv[B_ddh,b]|` |
| Game 2 → Game 4 (Difference Lemma, flag `Coll`) | `Pr[Coll] ≤ TCRadv[B_tcr,b] + 3 (c − 1)` |
| Game 4: `γ ←R Z_q` → `Z_q \ {αβ}` (Game 3's change, after the collision rule) | `1/q` |
| Game 4 → Game 5 (Difference Lemma, flag `Z₅`, `RejectBound`) | `c⁴ T/q` |
| Game 5 → Game 6 (`HideClose`) | `2 (c² − 1)` |
| `γ ←R Z_q \ {αβ}` → `Z_q` | `1/q` |
| `α, γ` → `D` | `2 (c − 1)` |
| Game 6 → Game 7 (KDF, `kdfReal_eq`, `kdfIdeal_eq`) | `|KDFadv[B_kdf,b]|` |
| `β` → `D`, then Game 7 = `B_s`'s experiment `b` (`cipher_eq`) | `c − 1` |

The book replaces `γ` by a non-DH exponent before the collision rule (Games 3, 4); we do it after,
so that the TCR wrapper samples `γ ← D` (a fair-coin machine cannot sample `Z_q \ {αβ}` exactly);
this costs a second `1/q` when coming back (the book's `(Q_d + 1)/q` becomes `(c⁴ T + 2)/q`).

`advantage_le` (the book's (12.20) for fixed-bit wrappers):

  `|1CCAadv[A, E_CS]| ≤ Σ_b (|DDHadv[B_ddh,b]| + TCRadv[B_tcr,b] + |KDFadv[B_kdf,b]|)`
  `                    + |1CCAadv[B_s, E_s]| + 2 (8 (c − 1) + 2/q + c⁴ T/q + 2 (c² − 1))`.
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

/-- **(12.27)** (Lemma 12.8): in Game 5 the event `Z₅` has probability at most `c⁴ · T / q`. -/
def RejectBound : Prop :=
  ∀ (D : PMF ℕ) (c : ℝ), 1 ≤ c → (∀ a, D a ≤ ENNReal.ofReal c * uniformZ C.P.q a) →
    ∀ (b : Bool) (A : Machine 2),
      pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqL C) (badL C))
        flag ≤ c ^ 4 * A.time / C.P.q

/-- **(12.28)** (Lemma 12.6): Games 5 and 6 are within `2 (c² − 1)`. -/
def HideClose : Prop :=
  ∀ (D : PMF ℕ) (c : ℝ), 1 ≤ c → (∀ a, D a ≤ ENNReal.ofReal c * uniformZ C.P.q a) →
    ∀ (b : Bool) (A : Machine 2),
      |pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqL C) badNone) win -
        pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kHid C) (dqL C) badNone)
          win| ≤ 2 * (c ^ 2 - 1)

/-- The statistical error per bit: `8 (c − 1) + 2/q + c⁴ T/q + 2 (c² − 1)`. -/
noncomputable def statErr (q : ℕ) (c : ℝ) (T : ℕ) : ℝ :=
  8 * (c - 1) + 2 * (1 / (q : ℝ)) + c ^ 4 * T / q + 2 * (c ^ 2 - 1)

/-- **The chain of games for a fixed bit `b`.** -/
theorem bit_chain (hv : C.P.Valid) {secK zLen : ℕ} (hK : C.pK = ElGamal.kdfParams C.P secK zLen)
    (hWD : KDF.WellDefined C.pK C.h) (hlen : C.pC.keyLen = C.pK.zLen)
    {impl : Impl PKE.sig} {D : PMF ℕ} {st : ℕ → Rest → List Bool} (hl : Laws C impl D st)
    (hD : ∀ a ∈ D.support, a < C.P.q) {c : ℝ} (hc : 1 ≤ c)
    (hDc : ∀ a, D a ≤ ENNReal.ofReal c * uniformZ C.P.q a)
    (hRB : RejectBound C) (hHC : HideClose C) (b : Bool) (A : Machine 2)
    {Bd Bk : Machine} {Bt : Machine 1} {Bs : Machine 2}
    (hBd : DDHLaw C b A D Bd) (hBt : TCRLaw C b A D Bt) (hBk : KDFLaw C b A D Bk)
    (hBs : CipherLaw C A D Bs) :
    |outputsOne (PKE.ccaExp C.p impl true b A) - outputsOne (AE.ccaExp C.pC C.e true b Bs)| ≤
      |Bd.acceptProb C.P.desc.ddhReal - Bd.acceptProb C.P.desc.ddhIdeal| +
        prob (TCRHash.tcrExp C.pH C.hH Bt) (fun w => w = true) +
        |KDF.kdfProb C.pK C.h false Bk - KDF.kdfProb C.pK C.h true Bk| +
        statErr C.P.q c A.time := by
  have hq2 : 2 ≤ C.P.q := hv.2.1.two_le
  have hDc' : ∀ α β a, (fun _ _ => D : ℕ → ℕ → PMF ℕ) α β a ≤ ENNReal.ofReal c * gU C α β a :=
    fun _ _ a => hDc a
  -- Game 0 = Game 1, then `α, β` uniform
  have e0 := outputsOne_real C hv hl hD b A
  have s1 := game_swap_α C b A hc hDc D (gDH C) D (kReal C) (dqReal C) badNone win
  have s2 := game_swap_β C b A (uniformZ C.P.q) hc hDc (gDH C) D (kReal C) (dqReal C) badNone win
  -- DDH
  have d1 := ddhReal_accept C hBd
  have d2 := ddhIdeal_accept C hBd
  -- the collision rule
  have w1 := game_win_bad C b A (uniformZ C.P.q) (uniformZ C.P.q) (gU C) D (kReal C) (dqReal C) badNone (badColl C)
  have f1 := game_flag_hop C b A (uniformZ C.P.q) (uniformZ C.P.q) (gU C) D (kReal C) (dqColl C) (dqReal C) (badColl C)
    fun α R β γ ĉ h => (dqReal_dqColl_agree C α R β γ ĉ h).symm
  have t1 := game_swap_α C b A hc hDc (uniformZ C.P.q) (gU C) D (kReal C) (dqReal C) (badColl C) flag
  have t2 := game_swap_β C b A D hc hDc (gU C) D (kReal C) (dqReal C) (badColl C) flag
  have t3 := game_swap_γ C b A D D hc hDc' D (kReal C) (dqReal C) (badColl C) flag
  -- `γ ≠ αβ`
  have n1 := game_gU_gNe C hq2 b A (uniformZ C.P.q) (uniformZ C.P.q) D (kReal C) (dqColl C) (badColl C) win
  -- the rule off `L_u`
  have w2 := game_win_bad C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqColl C) (badColl C) (badL C)
  have f2 := game_flag_hop C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqColl C) (dqL C) (badL C)
    fun α R β γ ĉ h => dqColl_dqL_agree C α R β γ ĉ h
  have r1 := hRB D c hc hDc b A
  have w3 := game_win_bad C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqL C) (badL C) badNone
  -- hiding
  have h1 := hHC D c hc hDc b A
  -- back to `γ ←R Z_q`, then `α, γ ← D`
  have n2 := game_gU_gNe C hq2 b A (uniformZ C.P.q) (uniformZ C.P.q) D (kHid C) (dqL C) badNone win
  have s3 := game_swap_α C b A hc hDc (uniformZ C.P.q) (gU C) D (kHid C) (dqL C) badNone win
  have s4 := game_swap_γ C b A D (uniformZ C.P.q) hc hDc' D (kHid C) (dqL C) badNone win
  -- KDF
  have k1 := kdfReal_eq C hv hK hWD hBk
  have k2 := kdfIdeal_eq C hv hK hlen hBk
  -- `β ← D`, then the cipher adversary
  have s5 := game_swap_β C b A D hc hDc (fun _ _ => D) D (kIdl C) (dqL C) badNone win
  have c1 := cipher_eq C hBs b
  have hT : 0 ≤ prob (TCRHash.tcrExp C.pH C.hH Bt) (fun w => w = true) := ENNReal.toReal_nonneg
  unfold TCRLaw at hBt
  unfold statErr
  rw [abs_le] at s1 s2 f1 t1 t2 t3 n1 f2 h1 n2 s3 s4 s5 ⊢
  have hq : (0 : ℝ) < C.P.q := by exact_mod_cast (show 0 < C.P.q by omega)
  obtain ⟨s1a, s1b⟩ := s1
  obtain ⟨s2a, s2b⟩ := s2
  obtain ⟨f1a, f1b⟩ := f1
  obtain ⟨t1a, t1b⟩ := t1
  obtain ⟨t2a, t2b⟩ := t2
  obtain ⟨t3a, t3b⟩ := t3
  obtain ⟨n1a, n1b⟩ := n1
  obtain ⟨f2a, f2b⟩ := f2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨n2a, n2b⟩ := n2
  obtain ⟨s3a, s3b⟩ := s3
  obtain ⟨s4a, s4b⟩ := s4
  obtain ⟨s5a, s5b⟩ := s5
  have adn := neg_abs_le (Bd.acceptProb C.P.desc.ddhReal - Bd.acceptProb C.P.desc.ddhIdeal)
  have adp := le_abs_self (Bd.acceptProb C.P.desc.ddhReal - Bd.acceptProb C.P.desc.ddhIdeal)
  have akn := neg_abs_le (KDF.kdfProb C.pK C.h false Bk - KDF.kdfProb C.pK C.h true Bk)
  have akp := le_abs_self (KDF.kdfProb C.pK C.h false Bk - KDF.kdfProb C.pK C.h true Bk)
  have fl0 : 0 ≤ pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqL C) (badL C)) flag :=
    ENNReal.toReal_nonneg
  have fl1 : 0 ≤ pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gU C) D (kReal C) (dqReal C) (badColl C)) flag :=
    ENNReal.toReal_nonneg
  have q1 : outputsOne (PKE.ccaExp C.p impl true b A) ≤ Bd.acceptProb C.P.desc.ddhReal + 2 * (c - 1) := by linarith
  have q2 : Bd.acceptProb C.P.desc.ddhIdeal ≤ pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqColl C) (badColl C)) win + prob (TCRHash.tcrExp C.pH C.hH Bt) (fun w => w = true) + 3 * (c - 1) + 1 / C.P.q := by linarith
  have q3 : pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqColl C) (badColl C)) win ≤ KDF.kdfProb C.pK C.h false Bk + c ^ 4 * A.time / C.P.q + 2 * (c ^ 2 - 1) + 1 / C.P.q + 2 * (c - 1) := by linarith
  have q4 : KDF.kdfProb C.pK C.h true Bk ≤ outputsOne (AE.ccaExp C.pC C.e true b Bs) + (c - 1) := by linarith
  have p1 : outputsOne (AE.ccaExp C.pC C.e true b Bs) ≤ KDF.kdfProb C.pK C.h true Bk + (c - 1) := by linarith
  have p2 : KDF.kdfProb C.pK C.h false Bk ≤ pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kHid C) (dqL C) badNone) win + 2 * (c - 1) + 1 / C.P.q := by linarith
  have p3 : pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kHid C) (dqL C) badNone) win ≤ pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqColl C) (badColl C)) win + c ^ 4 * A.time / C.P.q + 2 * (c ^ 2 - 1) := by linarith
  have p4 : pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gNe C) D (kReal C) (dqColl C) (badColl C)) win ≤ Bd.acceptProb C.P.desc.ddhIdeal + prob (TCRHash.tcrExp C.pH C.hH Bt) (fun w => w = true) + 3 * (c - 1) + 1 / C.P.q := by linarith
  have p5 : Bd.acceptProb C.P.desc.ddhReal ≤ outputsOne (PKE.ccaExp C.p impl true b A) + 2 * (c - 1) := by linarith
  have hfin : outputsOne (PKE.ccaExp C.p impl true b A) - outputsOne (AE.ccaExp C.pC C.e true b Bs) ≤
      |Bd.acceptProb C.P.desc.ddhReal - Bd.acceptProb C.P.desc.ddhIdeal| +
        prob (TCRHash.tcrExp C.pH C.hH Bt) (fun w => w = true) +
        |KDF.kdfProb C.pK C.h false Bk - KDF.kdfProb C.pK C.h true Bk| +
        (8 * (c - 1) + 2 * (1 / (C.P.q : ℝ)) + c ^ 4 * (A.time : ℝ) / C.P.q + 2 * (c ^ 2 - 1)) := by
    linarith only [q1, q2, q3, q4, adp, akp]
  constructor
  · linarith only [p1, p2, p3, p4, p5, adn, akn]
  · linarith only [hfin]

/-- **Theorem 12.9, law level** (fixed-bit wrappers): the 1CCA advantage of `A` against an
implementation with the laws of `E_CS` is at most the sum of the advantages of the wrappers plus
the statistical error, given the two information-theoretic steps. -/
theorem advantage_le (hv : C.P.Valid) {secK zLen : ℕ}
    (hK : C.pK = ElGamal.kdfParams C.P secK zLen)
    (hWD : KDF.WellDefined C.pK C.h) (hlen : C.pC.keyLen = C.pK.zLen)
    {impl : Impl PKE.sig} {D : PMF ℕ} {st : ℕ → Rest → List Bool} (hl : Laws C impl D st)
    (hD : ∀ a ∈ D.support, a < C.P.q) {c : ℝ} (hc : 1 ≤ c)
    (hDc : ∀ a, D a ≤ ENNReal.ofReal c * uniformZ C.P.q a)
    (hRB : RejectBound C) (hHC : HideClose C) (A : Machine 2)
    (Bd Bk : Bool → Machine) (Bt : Bool → Machine 1) (Bs : Machine 2)
    (hBd : ∀ b, DDHLaw C b A D (Bd b)) (hBt : ∀ b, TCRLaw C b A D (Bt b))
    (hBk : ∀ b, KDFLaw C b A D (Bk b)) (hBs : CipherLaw C A D Bs) :
    |outputsOne (PKE.ccaExp C.p impl true false A) - outputsOne (PKE.ccaExp C.p impl true true A)|
      ≤ (|(Bd false).acceptProb C.P.desc.ddhReal - (Bd false).acceptProb C.P.desc.ddhIdeal| +
          |(Bd true).acceptProb C.P.desc.ddhReal - (Bd true).acceptProb C.P.desc.ddhIdeal|) +
        (prob (TCRHash.tcrExp C.pH C.hH (Bt false)) (fun w => w = true) +
          prob (TCRHash.tcrExp C.pH C.hH (Bt true)) (fun w => w = true)) +
        (|KDF.kdfProb C.pK C.h false (Bk false) - KDF.kdfProb C.pK C.h true (Bk false)| +
          |KDF.kdfProb C.pK C.h false (Bk true) - KDF.kdfProb C.pK C.h true (Bk true)|) +
        |outputsOne (AE.ccaExp C.pC C.e true false Bs) - outputsOne (AE.ccaExp C.pC C.e true true Bs)|
        + 2 * statErr C.P.q c A.time := by
  have h0 := bit_chain C hv hK hWD hlen hl hD hc hDc hRB hHC false A (hBd false) (hBt false)
    (hBk false) hBs
  have h1 := bit_chain C hv hK hWD hlen hl hD hc hDc hRB hHC true A (hBd true) (hBt true)
    (hBk true) hBs
  have := abs_sub_le (outputsOne (PKE.ccaExp C.p impl true false A))
    (outputsOne (AE.ccaExp C.pC C.e true false Bs)) (outputsOne (PKE.ccaExp C.p impl true true A))
  have := abs_sub_le (outputsOne (AE.ccaExp C.pC C.e true false Bs))
    (outputsOne (AE.ccaExp C.pC C.e true true Bs)) (outputsOne (PKE.ccaExp C.p impl true true A))
  rw [abs_sub_comm (outputsOne (AE.ccaExp C.pC C.e true true Bs))] at this
  linarith

end CramerShoup

end Foundations
