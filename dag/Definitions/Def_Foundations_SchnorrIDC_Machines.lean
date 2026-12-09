import Definitions.Def_Foundations_Schnorr_Machines
import Definitions.Def_Foundations_Impl_SchnorrIDC

/-!
# Explicit machines for Schnorr's identification protocol (`LawsC`)

Boneh–Shoup (v0.6), Section 19.1, Fig. 19.1 (p. 756): the five algorithms `G`, `P₁`, `V₁`, `P₂`,
`V₂` of Schnorr's identification protocol over the order-`q` subgroup `⟨g⟩` of `Z_p^*`, as tape
programs with the output laws `SchnorrID.LawsC P p ℓ t` of `Def_Foundations_Impl_SchnorrIDC`
(`IDImpl.lawsC`) and a polynomial cost (`IDImpl.cost_le`). Together they prove
`Foundations.SchnorrID.machines_existC` (`machines_existC`).

The machines reuse the pieces of Schnorr's Sigma-protocol machines
(`Def_Foundations_Schnorr_Machines`, namespace `Foundations.SchnorrM`): the machine shape
`machB t setup core post n` (42 tapes, `t` coins on tape `2`, bounded input loader for `n` bits,
law on every input: `run_machB`), the constants `setupC`, the arithmetic cores `coreP1`, `coreP2`,
`coreV`, the outputs `postP1`, `postP2`, `postV`, and the checked frame parser `chkN`.

## Encodings

Every machine gets `encodeTuple (ID.paramsWord p :: args)` with `ID.paramsWord p = (1^λ)` (its
frame has `FpwI = 4λ + 3` bits, `FpwI_eq`). `w = P.width = ⌊log₂ p⌋ + 1`, `S = ⌊log₂ q⌋ + 1`;
group elements are `grp P u` (`w` bits), exponents `sc P a` (`S` bits), challenges `c ∈ {0,1}^ℓ`,
the verifier state `vst = vstOf u' c = encodeTuple [u', c]` with `u' = cutW P u`.

## The machines (loader bound `nInI = FpwI + 8w + 4ℓ + 8`)

* `G` and `P₁` (`t` coins): Schnorr's `P₁` machine verbatim — `α := R mod q`, output
  `(g^α mod p, α)` (`out_P1`), so `G = (vkOf α, sc α)` and `P₁(sk) = (g^β, β)` with `α, β` from
  `expSampler q t` (`law_gen`, `law_prove1`; `P₁` ignores its input, as in the book).
* `V₁` (`ℓ` coins `c` on tape `2`): skip the parameters and `vk`, checked parse of `u` into tape
  `11` (`chkN`: the flag tape `14` is raised unless `u` has exactly `w` bits, `setup_V1`); copy `c`
  (primitive `copy`), output `frame c`, build `frame u' ++ frame c` on the scratch tape `20`
  (`u' = u` if the flag is clear, else `[]`), output its frame (`out_V1`): the output is
  `encodeTuple [c, vstOf (cutW P u) c]` for every `u` (`law_verify1`). Empty core (`coreN`).
* `P₂` (no coins): parse `α`, `α_t`, `c`; `α_z := (α_t + α · c) mod q` (Schnorr's `coreP2`;
  `law_prove2`).
* `V₂` (deterministic): parse `vk` into register `10`; checked parse of the frame of `vst` (exactly
  `2w + 2ℓ + 2` bits, else flag) onto the scratch tape `20`, from which `11 := u'`, `12 := c`;
  checked parse of `z` (exactly `S` bits); then Schnorr's verifier core and output
  (`coreV`, `postV`). On every stored `u'` and every `z` the output is `[decide (Acc …)]`
  (`out_V2`: a clear flag certifies `|u'| = w` and `|z| = S`, `flag_V2`, because frames are
  prefix-free), hence `law_verify2` via `acc_cutW`.

## Cost

Each machine satisfies `Shape t' setup core post AbdI BbdI` with `AbdI = 3t + FpwI + 30w + 23ℓ +
10S + 60` and `BbdI = 16w + 3S + 25ℓ + 60`; with `X = w + t + ℓ + λ + 1` the clock is at most
`8018 · (160 X)^4` and the description length at most `1038 · 3^42 · (70000 X)^2` (the bounds of
`SchnorrM.mach_cost_le`). Hence (`cost_le`)

  `ID.cost implI ≤ costCI · (w + t + ℓ + λ + 1)^dI`, `costCI = 5 · 8018 · 160^4 +
  5 · 1038 · 3^42 · 70000^2`, `dI = 4`.

The constant is dominated by the description length of a 42-tape machine; it is not optimized.
-/

set_option linter.unusedSimpArgs false

namespace Foundations.SchnorrIDM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl
open scoped ENNReal

namespace IDImpl

open NumberKit

variable (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ)

/-- The parameters word `(1^λ)` of the identification protocol. -/
def pwI : List Bool := ID.paramsWord p
/-- The length of the frame of the parameters word. -/
def FpwI : ℕ := (MultiTapeTM.frame (pwI p)).length

theorem FpwI_eq : FpwI p = 4 * p.secBits + 3 := by
  simp [FpwI, pwI, ID.paramsWord, Prog.length_frame, Prog.encodeTuple_cons, Prog.encodeTuple_nil,
    unary]
  ring

/-- A bound on the honest input lengths of all five algorithms (the loader bound). -/
def nInI : ℕ := FpwI p + 8 * P.width + 4 * ℓ + 8

/-! ### `P₂`: `α_z = α_t + α c mod q` -/

/-- The constants; skip the parameters; `10 := α ++ 0…`, `11 := α_t ++ 0…`, `12 := c`. -/
def setupP2I : Prog 42 :=
  setupC P ⨾ dropN 0 (FpwI p) ⨾ rd 10 (Sw P) (pad P (Sw P)) ⨾ rd 11 (Sw P) (pad P (Sw P)) ⨾
    rd 12 ℓ []

variable {P p ℓ t}

theorem setup_P2I (X A C u : List Bool) (hX : X.length = Sw P) (hA : A.length = Sw P)
    (hc : C.length = ℓ) :
    let s := run (setupP2I P p ℓ) (Function.update (inputStore 0
      (encodeTuple [pwI p, X, A, C])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 1 = [] ∧ s 10 = X ++ pad P (Sw P) ∧ s 11 = A ++ pad P (Sw P) ∧
      s 12 = C := by
  intro s
  simp only [s, setupP2I, run_seq]
  have hI := init_setupC P (encodeTuple [pwI p, X, A, C]) u
  set s1 := run (setupC P) (Function.update (inputStore 0 (encodeTuple [pwI p, X, A, C])) 2 u)
  have b10 := hI.blank 10 (by decide)
  have b11 := hI.blank 11 (by decide)
  have b12 := hI.blank 12 (by decide)
  rw [run_skip s1 (pwI p) _ (by rw [hI.t0, frame_append]) (FpwI p) rfl]
  rw [run_rd (o := 10) (by decide) _ X (encodeTuple [A, C]) _ (by simp [frame_append]) _ hX]
  rw [run_rd (o := 11) (by decide) _ A (encodeTuple [C]) _ (by simp [frame_append]) _ hA]
  rw [run_rd (o := 12) (by decide) _ C [] _ (by simp [frame_append, Prog.encodeTuple_nil]) _ hc]
  have hB := hI.blank19
  have hC := hI.consts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 10 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    have : j ≠ 12 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hC.h3, hC.h4, hC.h5, hC.h6, hC.h7, hC.h8, hC.h9]
  · simp [hI.t1]
  · simp [b10]
  · simp [b11]
  · simp [b12]

/-! ### `V₁`: draw `c`, store the commitment cut to `w` bits -/

variable (P p ℓ) in
/-- The constants; skip the parameters and `vk`; checked parse of `u` into `11` (flag `14` unless
`u` has exactly `w` bits). -/
def setupV1 : Prog 42 :=
  setupC P ⨾ dropN 0 (FpwI p) ⨾ dropN 0 (2 * P.width + 1) ⨾ chkN 11 0 14 P.width

/-- The empty core (a no-op primitive). -/
def coreN : Prog 42 := .prim (.copy 1 1)

variable (P ℓ) in
/-- Output `(c, (u', c))`: `12 := c`; frame `c`; `20 := frame u'` (`u' = u` if the flag `14` is
blank, else `[]`) `++ frame c`; frame `[20]`. -/
def postV1 : Prog 42 :=
  .prim (.copy 12 2) ⨾ outG 1 2 ℓ ⨾ .ifBlank 14 (outG 20 11 P.width) (emitW 20 [false]) ⨾
    outG 20 12 ℓ ⨾ .ifBlank 14 (outG 1 20 (2 * P.width + 2 * ℓ + 2)) (outG 1 20 (2 * ℓ + 2))

theorem run_coreN (s : Store 42) : run coreN s = s := by
  simp [coreN, run_prim, Prim.apply]

theorem setup_V1 (V U c : List Bool) (hV : V.length = P.width) :
    let s := run (setupV1 P p) (Function.update (inputStore 0
      ((encodeTuple [pwI p, V, U]).take (nInI P p ℓ + 1))) 2 c)
    s 1 = [] ∧ s 2 = c ∧ s 12 = [] ∧ s 20 = [] ∧
      (U.length = P.width → s 14 = [] ∧ s 11 = U) ∧ (U.length ≠ P.width → s 14 ≠ []) := by
  intro s
  have hx : encodeTuple [pwI p, V, U] =
      MultiTapeTM.frame (pwI p) ++ (MultiTapeTM.frame V ++ MultiTapeTM.frame U) := by
    simp [frame_append, Prog.encodeTuple_nil]
  have h1 : (MultiTapeTM.frame (pwI p)).length ≤ nInI P p ℓ + 1 := by
    rw [nInI, FpwI]; omega
  have h2 : (MultiTapeTM.frame V).length ≤
      nInI P p ℓ + 1 - (MultiTapeTM.frame (pwI p)).length := by
    rw [Prog.length_frame, hV, nInI, FpwI]; omega
  set K := nInI P p ℓ + 1 - (MultiTapeTM.frame (pwI p)).length - (MultiTapeTM.frame V).length
    with hK
  have hKv : K = 6 * P.width + 4 * ℓ + 8 := by
    rw [hK, nInI, FpwI, Prog.length_frame, Prog.length_frame, hV]; omega
  simp only [s, hx, take_app_ge h1, take_app_ge h2, ← hK, setupV1, run_seq]
  have hI := init_setupC P (MultiTapeTM.frame (pwI p) ++
    (MultiTapeTM.frame V ++ (MultiTapeTM.frame U).take K)) c
  rw [run_skip _ (pwI p) _ hI.t0 (FpwI p) rfl]
  rw [run_skipW _ V ((MultiTapeTM.frame U).take K) (by simp) P.width hV]
  set s2 := Function.update (Function.update (run (setupC P) (Function.update (inputStore 0
    (MultiTapeTM.frame (pwI p) ++ (MultiTapeTM.frame V ++ (MultiTapeTM.frame U).take K))) 2
      c)) 0 (MultiTapeTM.frame V ++ (MultiTapeTM.frame U).take K)) 0
      ((MultiTapeTM.frame U).take K) with hs2
  have e0 : s2 0 = (MultiTapeTM.frame U).take K := by simp [hs2]
  have b11 := hI.blank 11 (by decide)
  have b14 := hI.blank 14 (by decide)
  have b12 := hI.blank 12 (by decide)
  have b20 := hI.blank 20 (by decide)
  have e11 : s2 11 = [] := by simp [hs2, b11]
  have e14 : s2 14 = [] := by simp [hs2, b14]
  refine ⟨?_, ?_, ?_, ?_, fun hU => ?_, fun hU h0 => ?_⟩
  · rw [chkN_other (by decide) (by decide) (by decide)]; simp [hs2, hI.t1]
  · rw [chkN_other (by decide) (by decide) (by decide)]; simp [hs2, hI.t2]
  · rw [chkN_other (by decide) (by decide) (by decide)]; simp [hs2, b12]
  · rw [chkN_other (by decide) (by decide) (by decide)]; simp [hs2, b20]
  · have hl : (MultiTapeTM.frame U).length ≤ K := by
      simp [Prog.length_frame, hU, hKv]; omega
    rw [List.take_of_length_le hl] at e0
    rw [← hU, run_chkN (o := 11) (x := 0) (f := 14) (by decide) U [] s2 (by rw [e0, List.append_nil])]
    simp [e11, e14]
  · obtain ⟨u0, r, hu0, hur⟩ := frame_of_chkN (o := (11 : Fin 42)) (x := 0) (f := 14) (by decide)
      (by decide) (by decide) P.width s2 e14 h0
    have := frame_take_inj u0 U r [] K (by rw [List.append_nil, ← hur, e0])
    exact hU (this ▸ hu0)

theorem outG_at_o {o a : Fin 42} (ha : a ≠ o) (w : ℕ) (t : Store 42) (hw : w ≤ (t a).length) :
    run (outG o a w) t o = t o ++ MultiTapeTM.frame ((t a).take w) := by
  rw [run_outG ha w t hw]; simp [ha.symm]

theorem outG_at_a {o a : Fin 42} (ha : a ≠ o) (w : ℕ) (t : Store 42) (hw : w ≤ (t a).length) :
    run (outG o a w) t a = (t a).drop w := by
  rw [run_outG ha w t hw]; simp

theorem outG_at_j {o a j : Fin 42} (ha : a ≠ o) (w : ℕ) (t : Store 42) (hw : w ≤ (t a).length)
    (hjo : j ≠ o) (hja : j ≠ a) : run (outG o a w) t j = t j := by
  rw [run_outG ha w t hw]; simp [hjo, hja]

theorem out_V1 (s : Store 42) (c U : List Bool) (hc : c.length = ℓ) (h1 : s 1 = [])
    (h2 : s 2 = c) (h20 : s 20 = [])
    (hU : (s 14 = [] ∧ s 11 = U ∧ U.length = P.width) ∨ (s 14 ≠ [] ∧ U = [])) :
    run (postV1 P ℓ) (run coreN s) 1 = encodeTuple [c, SchnorrID.vstOf U c] := by
  rw [run_coreN]
  simp only [postV1, run_seq]
  set S0 := run (.prim (.copy 12 2)) s with hS0
  have a0 : ∀ j : Fin 42, j ≠ 12 → S0 j = s j := fun j hj => by
    simp [hS0, run_prim, Prim.apply, hj]
  have a12 : S0 12 = c := by simp [hS0, run_prim, Prim.apply, h2]
  have a2 : S0 2 = c := by rw [a0 2 (by decide), h2]
  have hcl : ℓ ≤ (S0 2).length := by rw [a2, hc]
  set S1 := run (outG 1 2 ℓ) S0 with hS1
  have b1 : S1 1 = MultiTapeTM.frame c := by
    rw [hS1, outG_at_o (by decide) ℓ S0 hcl, a0 1 (by decide), h1, a2, ← hc, List.take_length]
    rfl
  have b0 : ∀ j : Fin 42, j ≠ 1 → j ≠ 2 → j ≠ 12 → S1 j = s j := fun j h1 h2 h12 => by
    rw [hS1, outG_at_j (by decide) ℓ S0 hcl h1 h2, a0 j h12]
  have b12 : S1 12 = c := by rw [hS1, outG_at_j (by decide) ℓ S0 hcl (by decide) (by decide), a12]
  have hcl' : ℓ ≤ (S1 12).length := by rw [b12, hc]
  rcases hU with ⟨h14, h11, hUl⟩ | ⟨h14, rfl⟩
  · have hS2 : run (.ifBlank 14 (outG 20 11 P.width) (emitW 20 [false])) S1 =
        run (outG 20 11 P.width) S1 := by
      rw [run_ifBlank, if_pos (by rw [b0 14 (by decide) (by decide) (by decide), h14])]
    rw [hS2]
    have hUl' : P.width ≤ (S1 11).length := by
      rw [b0 11 (by decide) (by decide) (by decide), h11, hUl]
    set S2 := run (outG 20 11 P.width) S1 with hS2d
    have c20 : S2 20 = MultiTapeTM.frame U := by
      rw [hS2d, outG_at_o (by decide) _ S1 hUl', b0 20 (by decide) (by decide) (by decide), h20,
        b0 11 (by decide) (by decide) (by decide), h11, ← hUl, List.take_length]
      rfl
    have c12 : S2 12 = c := by
      rw [hS2d, outG_at_j (by decide) _ S1 hUl' (by decide) (by decide), b12]
    have c1 : S2 1 = MultiTapeTM.frame c := by
      rw [hS2d, outG_at_j (by decide) _ S1 hUl' (by decide) (by decide), b1]
    have c14 : S2 14 = [] := by
      rw [hS2d, outG_at_j (by decide) _ S1 hUl' (by decide) (by decide),
        b0 14 (by decide) (by decide) (by decide), h14]
    have hcl2 : ℓ ≤ (S2 12).length := by rw [c12, hc]
    set S3 := run (outG 20 12 ℓ) S2 with hS3
    have d20 : S3 20 = MultiTapeTM.frame U ++ MultiTapeTM.frame c := by
      rw [hS3, outG_at_o (by decide) _ S2 hcl2, c20, c12, ← hc, List.take_length]
    have d1 : S3 1 = MultiTapeTM.frame c := by
      rw [hS3, outG_at_j (by decide) _ S2 hcl2 (by decide) (by decide), c1]
    have d14 : S3 14 = [] := by
      rw [hS3, outG_at_j (by decide) _ S2 hcl2 (by decide) (by decide), c14]
    rw [run_ifBlank, if_pos d14]
    have hl : 2 * P.width + 2 * ℓ + 2 ≤ (S3 20).length := by
      rw [d20]; simp [Prog.length_frame, hUl, hc]; omega
    rw [outG_at_o (by decide) _ S3 hl, d1, d20, List.take_of_length_le (by
      simp [Prog.length_frame, hUl, hc]; omega)]
    simp [SchnorrID.vstOf, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  · have hS2 : run (.ifBlank 14 (outG 20 11 P.width) (emitW 20 [false])) S1 =
        run (emitW 20 [false]) S1 := by
      rw [run_ifBlank, if_neg (by rw [b0 14 (by decide) (by decide) (by decide)]; exact h14)]
    rw [hS2, NumberKit.run_emitW]
    set S2 := Function.update S1 20 (S1 20 ++ [false]) with hS2d
    have c20 : S2 20 = MultiTapeTM.frame [] := by
      simp [hS2d, b0 20 (by decide) (by decide) (by decide), h20, NumberKit.frame_eq,
        NumberKit.frameBody]
    have c12 : S2 12 = c := by simp [hS2d, b12]
    have c1 : S2 1 = MultiTapeTM.frame c := by simp [hS2d, b1]
    have c14 : S2 14 = s 14 := by simp [hS2d, b0 14 (by decide) (by decide) (by decide)]
    have hcl2 : ℓ ≤ (S2 12).length := by rw [c12, hc]
    set S3 := run (outG 20 12 ℓ) S2 with hS3
    have d20 : S3 20 = MultiTapeTM.frame [] ++ MultiTapeTM.frame c := by
      rw [hS3, outG_at_o (by decide) _ S2 hcl2, c20, c12, ← hc, List.take_length]
    have d1 : S3 1 = MultiTapeTM.frame c := by
      rw [hS3, outG_at_j (by decide) _ S2 hcl2 (by decide) (by decide), c1]
    have d14 : S3 14 = s 14 := by
      rw [hS3, outG_at_j (by decide) _ S2 hcl2 (by decide) (by decide), c14]
    rw [run_ifBlank, if_neg (by rw [d14]; exact h14)]
    have hl : 2 * ℓ + 2 ≤ (S3 20).length := by
      rw [d20]; simp [Prog.length_frame, hc]
    rw [outG_at_o (by decide) _ S3 hl, d1, d20, List.take_of_length_le (by
      simp [Prog.length_frame, hc])]
    simp [SchnorrID.vstOf, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-! ### `V₂`: parse `vk`, the stored `(u', c)` and `z` (checked), then Schnorr's check -/

variable (P p ℓ) in
/-- The constants, skip the parameters, `10 := vk ++ 0`. -/
def preV2 : Prog 42 := setupC P ⨾ dropN 0 (FpwI p) ⨾ rd 10 P.width [false]

variable (P ℓ) in
/-- Checked parse of the frame of `vst` (exactly `2w + 2ℓ + 2` bits, else flag `14`) onto the
scratch tape `20`; from it `11 := u' ++ 0` and `12 := c`; then `13 := z` (checked: exactly
`⌊log₂ q⌋ + 1` bits, else flag `14`), padded. -/
def restV2 : Prog 42 :=
  chkN 20 0 14 (2 * P.width + 2 * ℓ + 2) ⨾ unframeN 11 20 P.width ⨾ emitW 11 [false] ⨾
    unframeN 12 20 ℓ ⨾ chkN 13 0 14 (Sw P) ⨾ emitW 13 (pad P (Sw P))

variable (P p ℓ) in
/-- The setup of `V₂`. -/
def setupV2 : Prog 42 := preV2 P p ⨾ restV2 P ℓ

theorem pre_V2 (Y R u : List Bool) (hY : Y.length = P.width) :
    let s := run (preV2 P p) (Function.update (inputStore 0
      (MultiTapeTM.frame (pwI p) ++ (MultiTapeTM.frame Y ++ R))) 2 u)
    s 0 = R ∧ s 1 = [] ∧ s 10 = Y ++ [false] ∧ s 11 = [] ∧ s 12 = [] ∧ s 13 = [] ∧
      s 14 = [] ∧ Blank19 s ∧ Consts P s := by
  intro s
  simp only [s, preV2, run_seq]
  have hI := init_setupC P (MultiTapeTM.frame (pwI p) ++ (MultiTapeTM.frame Y ++ R)) u
  set s1 := run (setupC P) (Function.update (inputStore 0
    (MultiTapeTM.frame (pwI p) ++ (MultiTapeTM.frame Y ++ R))) 2 u)
  rw [run_skip s1 (pwI p) _ hI.t0 (FpwI p) rfl]
  rw [run_rd (o := 10) (by decide) _ Y R _ (by simp) _ hY]
  have b := hI.blank
  refine ⟨by simp, by simp [hI.t1], by simp [b 10 (by decide)],
    by simp [b 11 (by decide)], by simp [b 12 (by decide)], by simp [b 13 (by decide)],
    by simp [b 14 (by decide)],
    (((hI.blank19.update (j := 0) (by decide) _).update (j := 0) (by decide) _).update (j := 10)
      (by decide) _),
    (((hI.consts.update (j := 0) (by decide) _).update (j := 0) (by decide) _).update (j := 10)
      (by decide) _)⟩

theorem rest_V2_good (s : Store 42) (U C Z r : List Bool) (hU : U.length = P.width)
    (hC : C.length = ℓ) (hZ : Z.length = Sw P)
    (hs0 : s 0 = MultiTapeTM.frame (MultiTapeTM.frame U ++ MultiTapeTM.frame C) ++
      (MultiTapeTM.frame Z ++ r))
    (h11 : s 11 = []) (h12 : s 12 = []) (h13 : s 13 = []) (h20 : s 20 = []) :
    let s' := run (restV2 P ℓ) s
    s' 11 = U ++ [false] ∧ s' 12 = C ∧ s' 13 = Z ++ pad P (Sw P) ∧
      ∀ j : Fin 42, j ≠ 0 → j ≠ 11 → j ≠ 12 → j ≠ 13 → s' j = s j := by
  intro s'
  simp only [s', restV2, run_seq]
  have hV : 2 * P.width + 2 * ℓ + 2 = (MultiTapeTM.frame U ++ MultiTapeTM.frame C).length := by
    simp [Prog.length_frame, hU, hC]; omega
  rw [hV, run_chkN (o := 20) (x := 0) (f := 14) (by decide) _ _ s hs0]
  rw [← hU, run_unframeN (o := 11) (x := 20) (by decide) U (MultiTapeTM.frame C) _
    (by simp [h20])]
  rw [NumberKit.run_emitW 11]
  rw [← hC, run_unframeN (o := 12) (x := 20) (by decide) C [] _ (by simp)]
  rw [← hZ, run_chkN (o := 13) (x := 0) (f := 14) (by decide) Z r _ (by simp), NumberKit.run_emitW 13]
  refine ⟨by simp [h11], by simp [h12], by simp [h13], fun j h0 h11 h12 h13 => ?_⟩
  by_cases h20' : j = 20
  · subst h20'; simp [h20]
  · simp [h0, h11, h12, h13, h20']

theorem flag_V2 (s : Store 42) (h14 : s 14 = []) (U c z : List Bool) (hc : c.length = ℓ)
    (K : ℕ) (hK : 6 * P.width + 4 * ℓ + 8 ≤ K)
    (hs0 : s 0 = (MultiTapeTM.frame (MultiTapeTM.frame U ++ MultiTapeTM.frame c) ++
      (MultiTapeTM.frame z ++ [])).take K)
    (h : run (restV2 P ℓ) s 14 = []) : U.length = P.width ∧ z.length = Sw P := by
  simp only [restV2, run_seq] at h
  rw [NumberKit.run_emitW, Function.update_of_ne (by decide)] at h
  set s1 := run (chkN 20 0 14 (2 * P.width + 2 * ℓ + 2)) s with hs1
  set S := run (unframeN 12 20 ℓ) (run (emitW 11 [false]) (run (unframeN 11 20 P.width) s1)) with hS
  obtain ⟨e, he⟩ := chkN_flag (o := (13 : Fin 42)) (x := 0) (f := 14) (by decide) (by decide)
    (Sw P) S
  have hZf := h
  rw [he, List.append_eq_nil_iff] at h
  have eS : ∀ j : Fin 42, j ≠ 11 → j ≠ 12 → j ≠ 20 → S j = s1 j := fun j h11 h12 h20 => by
    rw [hS, unframeN_other h12 h20, NumberKit.run_emitW, Function.update_of_ne h11,
      unframeN_other h11 h20]
  have hm : s1 14 = [] := by rw [← eS 14 (by decide) (by decide) (by decide)]; exact h.1
  obtain ⟨V0, r, hV0, hur⟩ := frame_of_chkN (o := (20 : Fin 42)) (x := 0) (f := 14) (by decide)
    (by decide) (by decide) _ s h14 hm
  have hVV := frame_take_inj V0 (MultiTapeTM.frame U ++ MultiTapeTM.frame c) r
    (MultiTapeTM.frame z ++ []) K (by rw [← hur, hs0])
  subst hVV
  have hUl : U.length = P.width := by
    simp [Prog.length_frame, hc] at hV0; omega
  refine ⟨hUl, ?_⟩
  have hK1 : (MultiTapeTM.frame (MultiTapeTM.frame U ++ MultiTapeTM.frame c)).length ≤ K := by
    simp [Prog.length_frame, hc, hUl]; omega
  rw [take_app_ge hK1] at hs0
  have hr : r = (MultiTapeTM.frame z ++ []).take
      (K - (MultiTapeTM.frame (MultiTapeTM.frame U ++ MultiTapeTM.frame c)).length) := by
    rw [hur] at hs0; exact List.append_cancel_left hs0
  have h10 : s1 0 = r := by
    rw [hs1, ← hV0, run_chkN (o := 20) (x := 0) (f := 14) (by decide) _ r s hur]; simp
  have hS0 : S 0 = r := by rw [eS 0 (by decide) (by decide) (by decide), h10]
  obtain ⟨z0, r', hz0, hzr⟩ := frame_of_chkN' (o := (13 : Fin 42)) (x := 0) (f := 14) (by decide)
    (by decide) (by decide) (Sw P) S hZf h.1
  rw [hS0, hr] at hzr
  have := frame_take_inj z0 z r' [] _ hzr.symm
  rw [← this, hz0]

theorem restV2_one (s : Store 42) : run (restV2 P ℓ) s 1 = s 1 := by
  simp only [restV2, run_seq]
  rw [NumberKit.run_emitW, Function.update_of_ne (by decide),
    chkN_other (by decide) (by decide) (by decide), unframeN_other (by decide) (by decide),
    NumberKit.run_emitW, Function.update_of_ne (by decide), unframeN_other (by decide) (by decide),
    chkN_other (by decide) (by decide) (by decide)]

open Classical in
/-- **The output of `V₂`** on every stored commitment `U` and every `z` (and a challenge
`c ∈ {0,1}^ℓ`): `[1]` exactly on the accepting conversations. -/
theorem out_V2 (hv : P.Valid) (a : ℕ) (U c z : List Bool) (hc : c.length = ℓ) :
    run postV (run coreV (run (setupV2 P p ℓ) (Function.update (inputStore 0
      ((encodeTuple [pwI p, SchnorrID.vkOf P a, SchnorrID.vstOf U c, z]).take
        (nInI P p ℓ + 1))) 2 []))) 1 =
      MultiTapeTM.frame [decide (Schnorr.Acc P (Schnorr.gen P ^ a).val U c z)] := by
  have hf := DHImpl.valid_facts hv
  have hSw := Sw_le hv
  let y : (Schnorr.rel P).Y := ⟨P.g ^ a % P.p, lt_trans (Nat.mod_lt _ (by omega)) hf.2.2.2, a, rfl⟩
  have hyv : (Schnorr.gen P ^ a).val = y.val := val_gen_pow a
  rw [hyv]
  set Y := Schnorr.grp P y.val with hYd
  have hvk : SchnorrID.vkOf P a = Y := by rw [SchnorrID.vkOf, hyv]
  have hY : Y.length = P.width := length_grp _
  set V := MultiTapeTM.frame U ++ MultiTapeTM.frame c with hVd
  have hvst : SchnorrID.vstOf U c = V := by
    simp [SchnorrID.vstOf, hVd, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  set R := MultiTapeTM.frame V ++ (MultiTapeTM.frame z ++ []) with hRd
  have hx : encodeTuple [pwI p, SchnorrID.vkOf P a, SchnorrID.vstOf U c, z] =
      MultiTapeTM.frame (pwI p) ++ (MultiTapeTM.frame Y ++ R) := by
    rw [hvk, hvst, hRd]; simp [frame_append, Prog.encodeTuple_nil]
  have h1 : (MultiTapeTM.frame (pwI p)).length ≤ nInI P p ℓ + 1 := by
    rw [nInI, FpwI]; omega
  have h2 : (MultiTapeTM.frame Y).length ≤ nInI P p ℓ + 1 - (MultiTapeTM.frame (pwI p)).length := by
    rw [Prog.length_frame, hY, nInI, FpwI]; omega
  rw [hx, take_app_ge h1, take_app_ge h2]
  set K := nInI P p ℓ + 1 - (MultiTapeTM.frame (pwI p)).length - (MultiTapeTM.frame Y).length
    with hK
  have hKv : K = 6 * P.width + 4 * ℓ + 8 := by
    rw [hK, nInI, FpwI, Prog.length_frame, Prog.length_frame, hY]; omega
  obtain ⟨p0, p1, p10, p11, p12, p13, p14, pB, pC⟩ := pre_V2 (p := p) Y (R.take K) [] hY
  simp only [setupV2, run_seq]
  set s0 := run (preV2 P p) (Function.update (inputStore 0
    (MultiTapeTM.frame (pwI p) ++ (MultiTapeTM.frame Y ++ R.take K))) 2 []) with hs0
  set s := run (restV2 P ℓ) s0 with hs
  rw [run_postV, coreV_other s 1 (Or.inl rfl), hs, restV2_one, p1, List.nil_append, ← hs]
  congr 3
  apply propext
  by_cases hl : U.length = P.width ∧ z.length = Sw P
  · have hRl : R.length ≤ K := by
      simp [hRd, hVd, Prog.length_frame, hl.1, hl.2, hc, hKv]
      omega
    rw [List.take_of_length_le hRl] at p0
    have p20 : s0 20 = [] := pB 20 (by decide)
    obtain ⟨g11, g12, g13, gO⟩ := rest_V2_good s0 U c z [] hl.1 hc hl.2
      (by rw [p0, hRd]) p11 p12 p13 p20
    rw [← hs] at g11 g12 g13 gO
    have s10 : s 10 = Y ++ [false] := by
      rw [gO 10 (by decide) (by decide) (by decide) (by decide), p10]
    have s14 : s 14 = [] := by rw [gO 14 (by decide) (by decide) (by decide) (by decide), p14]
    have hB : Blank19 s := fun j hj => by
      rw [gO j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
        (by rintro rfl; simp at hj)]; exact pB j hj
    have hC : Consts P s := ⟨by rw [gO 3 (by decide) (by decide) (by decide) (by decide), pC.h3],
      by rw [gO 4 (by decide) (by decide) (by decide) (by decide), pC.h4],
      by rw [gO 5 (by decide) (by decide) (by decide) (by decide), pC.h5],
      by rw [gO 6 (by decide) (by decide) (by decide) (by decide), pC.h6],
      by rw [gO 7 (by decide) (by decide) (by decide) (by decide), pC.h7],
      by rw [gO 8 (by decide) (by decide) (by decide) (by decide), pC.h8],
      by rw [gO 9 (by decide) (by decide) (by decide) (by decide), pC.h9]⟩
    have vY : val (s 10) = y.val := by
      rw [s10, val_append_false, hYd, val_grp y.2.1]
    have vT : val (s 11) = val U := by rw [g11, val_append_false]
    have vZ : val (s 13) = val z := by rw [g13, val_pad_app]
    have yp := stmt_lt y hv
    obtain ⟨c1, c14, c15, c16, c17, c18⟩ := run_coreV hv s hB hC
      (by rw [s10]; simp [hY, DHImpl.W]) (by rw [vY]; exact yp)
      (by rw [g11]; simp [hl.1, DHImpl.W]) (by rw [g13]; exact length_pad_app hl.2 (Sw_lt_W hv).le)
    rw [c14, c15, c16, c17, s14, acc_iff hv y U c z hl.1 hl.2, vT, vZ]
    by_cases hb : val U < P.p
    · rw [c18 (by rw [vT]; exact hb), vT, vY, g12,
        toBits_inj (lt_trans (Nat.mod_lt _ (by omega)) (DHImpl.p_lt_W hv))
          (lt_trans (Nat.mod_lt _ (by omega)) (DHImpl.p_lt_W hv))]
      simp [hb]
    · simp [hb]
  · have h14 : s 14 ≠ [] := by
      intro h0
      exact hl (flag_V2 s0 p14 U c z hc K (by rw [hKv]) (by rw [p0, hRd]) h0)
    rw [coreV_other s 14 (Or.inr rfl)]
    constructor
    · rintro ⟨h0, -⟩; exact absurd h0 h14
    · intro h; exact absurd (acc_len h) hl

/-! ### The machines and their shapes -/

variable (P p ℓ t)

/-- A bound on the primitives of the coins and the setups. -/
def AbdI : ℕ := 3 * t + FpwI p + 30 * P.width + 23 * ℓ + 10 * Sw P + 60
/-- A bound on the primitives of the outputs. -/
def BbdI : ℕ := 16 * P.width + 3 * Sw P + 25 * ℓ + 60

theorem shape_P1I : Shape t (setupC P) coreP1 (postP1 P) (AbdI P p ℓ t) (BbdI P ℓ) where
  lf_setup := lf_setupC P
  cf_setup := cf_setupC P
  wf_setup := wf_setupC P
  ng_core := rfl
  wf_core := ⟨WF.map uZ_inj ModArith.wf_mulModP, WF.map uA1_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreP1, tbC, Prog.tbC_map, ModArith.tbC_mulModP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreP1, tbD, Prog.tbD_map, ModArith.tbD_mulModP, ModArith.tbD_powModP]; omega
  lf_post := ⟨lf_outG _ _ _, lf_outG _ _ _⟩
  cf_post := cf_seq (cf_outG _ _ _) (cf_outG _ _ _)
  wf_post := ⟨wf_outG _ _ _, wf_outG _ _ _⟩
  pc_pre := by rw [pcount_setupC, AbdI]; omega
  pc_post := by simp only [postP1, pcount, pcount_outG, BbdI]; omega

theorem shape_P2I : Shape 0 (setupP2I P p ℓ) coreP2 (postP2 P) (AbdI P p ℓ t) (BbdI P ℓ) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _, lf_rd _ _ _, lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _)
    (cf_seq (cf_rd _ _ _) (cf_rd _ _ _))))
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_rd _ _ _, wf_rd _ _ _, wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uM2_inj ModArith.wf_mulModP, WF.map uS2_inj ModArith.wf_addModP⟩
  tbC_core := by simp only [coreP2, tbC, Prog.tbC_map, ModArith.tbC_mulModP, tbC_addModP]; omega
  tbD_core := by simp only [coreP2, tbD, Prog.tbD_map, ModArith.tbD_mulModP, tbD_addModP]; omega
  lf_post := lf_outG _ _ _
  cf_post := cf_outG _ _ _
  wf_post := wf_outG _ _ _
  pc_pre := by
    have := len_pad P (Sw P)
    simp only [setupP2I, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd, List.length_nil, AbdI]
    omega
  pc_post := by simp only [postP2, pcount_outG, BbdI]; omega

theorem shape_V1 : Shape ℓ (setupV1 P p) coreN (postV1 P ℓ) (AbdI P p ℓ t) (BbdI P ℓ) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_dropN' _, lf_chkN _ _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_seq (cf_dropN _) (cf_chkN _ _ _ _)))
  wf_setup := ⟨wf_setupC P, wf_dropN _ _, wf_dropN _ _, wf_chkN _ _ _ _⟩
  ng_core := rfl
  wf_core := trivial
  tbC_core := by simp [coreN, tbC]
  tbD_core := by simp [coreN, tbD]
  lf_post := ⟨trivial, lf_outG _ _ _, ⟨lf_outG _ _ _, lf_emitW _ _⟩, lf_outG _ _ _,
    ⟨lf_outG _ _ _, lf_outG _ _ _⟩⟩
  cf_post := by
    have h1 := cf_outG (1 : Fin 42) 2 ℓ
    have h2 := cf_outG (20 : Fin 42) 11 P.width
    have h3 := cf_emitW 20 [false]
    have h4 := cf_outG (20 : Fin 42) 12 ℓ
    have h5 := cf_outG (1 : Fin 42) 20 (2 * P.width + 2 * ℓ + 2)
    have h6 := cf_outG (1 : Fin 42) 20 (2 * ℓ + 2)
    simp only [postV1, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨trivial, h1, ⟨h2, h3⟩, h4, h5, h6⟩
  wf_post := ⟨trivial, wf_outG _ _ _, ⟨wf_outG _ _ _, wf_emitW _ _⟩, wf_outG _ _ _,
    ⟨wf_outG _ _ _, wf_outG _ _ _⟩⟩
  pc_pre := by
    simp only [setupV1, pcount, pcount_setupC, DHM.pcount_dropN, pcount_chkN, AbdI]
    omega
  pc_post := by
    simp only [postV1, pcount, pcount_outG, pcount_emitW, List.length_singleton, BbdI]
    omega

theorem shape_V2 : Shape 0 (setupV2 P p ℓ) coreV postV (AbdI P p ℓ t) (BbdI P ℓ) where
  lf_setup := ⟨⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _⟩, lf_chkN _ _ _ _, lf_unframeN _ _ _,
    lf_emitW _ _, lf_unframeN _ _ _, lf_chkN _ _ _ _, lf_emitW _ _⟩
  cf_setup := cf_seq (cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_rd _ _ _)))
    (cf_seq (cf_chkN _ _ _ _) (cf_seq (cf_unframeN _ _ _) (cf_seq (cf_emitW _ _)
      (cf_seq (cf_unframeN _ _ _) (cf_seq (cf_chkN _ _ _ _) (cf_emitW _ _))))))
  wf_setup := ⟨⟨wf_setupC P, wf_dropN _ _, wf_rd _ _ _⟩, wf_chkN _ _ _ _, wf_unframeN _ _ _,
    wf_emitW _ _, wf_unframeN _ _ _, wf_chkN _ _ _ _, wf_emitW _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uLT_inj SchnorrM.wf_ltP, WF.map uLZ_inj SchnorrM.wf_ltP, WF.map uVA_inj ModArith.wf_powModP,
    WF.map uVB_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [coreV, tbC, Prog.tbC_map, tbC_ltP, ModArith.tbC_powModP]; omega
  tbD_core := by simp only [coreV, tbD, Prog.tbD_map, tbD_ltP, ModArith.tbD_powModP]; omega
  lf_post := ⟨trivial, ⟨⟨⟨⟨lf_emitW _ _, lf_emitW _ _⟩, lf_emitW _ _⟩, lf_emitW _ _⟩, lf_emitW _ _⟩⟩
  cf_post := by
    have h1 := cf_emitW 1 (MultiTapeTM.frame [true])
    have h2 := cf_emitW 1 (MultiTapeTM.frame [false])
    simp only [postV, emitB, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true, Bool.true_and] at *
    exact ⟨⟨⟨⟨h1, h2⟩, h2⟩, h2⟩, h2⟩
  wf_post := ⟨trivial, ⟨⟨⟨⟨wf_emitW _ _, wf_emitW _ _⟩, wf_emitW _ _⟩, wf_emitW _ _⟩, wf_emitW _ _⟩⟩
  pc_pre := by
    have := len_pad P (Sw P)
    simp only [setupV2, preV2, restV2, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd,
      pcount_chkN, pcount_emitW, pcount_unframeN, List.length_nil, List.length_singleton, AbdI]
    omega
  pc_post := by simp only [postV, pcount, pcount_emitB, BbdI]; omega

/-- **Schnorr's identification protocol as machines**: `G` and `P₁` are `P₁` of Schnorr's Sigma
protocol machines (both draw `α ←R Z_q` and output `(g^α, α)`), `V₁` draws `c`, `P₂` computes
`α_z`, `V₂` checks; all with the bounded loader for inputs of at most `nInI` bits. -/
noncomputable def implI : Impl ID.sig where
  machine a :=
    if a = ID.Alg.gen then machB t (setupC P) coreP1 (postP1 P) (nInI P p ℓ)
    else if a = ID.Alg.prove1 then machB t (setupC P) coreP1 (postP1 P) (nInI P p ℓ)
    else if a = ID.Alg.verify1 then machB ℓ (setupV1 P p) coreN (postV1 P ℓ) (nInI P p ℓ)
    else if a = ID.Alg.prove2 then machB 0 (setupP2I P p ℓ) coreP2 (postP2 P) (nInI P p ℓ)
    else machB 0 (setupV2 P p ℓ) coreV postV (nInI P p ℓ)
  deterministic a h := by
    fin_cases a
    · simp [ID.sig, ID.Alg.gen] at h
    · simp [ID.sig, ID.Alg.gen, ID.Alg.prove1] at h
    · simp [ID.sig, ID.Alg.gen, ID.Alg.prove1, ID.Alg.verify1] at h
    · simp [ID.sig, ID.Alg.gen, ID.Alg.prove1, ID.Alg.verify1, ID.Alg.prove2] at h
    · simp only [ID.Alg.gen, ID.Alg.prove1, ID.Alg.verify1, ID.Alg.prove2]
      exact deterministic_machB (shape_V2 P p ℓ t) _

variable {P p ℓ t}

theorem m_gen : (implI P p ℓ t).machine ID.Alg.gen =
    machB t (setupC P) coreP1 (postP1 P) (nInI P p ℓ) := by
  simp [implI]
theorem m_prove1 : (implI P p ℓ t).machine ID.Alg.prove1 =
    machB t (setupC P) coreP1 (postP1 P) (nInI P p ℓ) := by
  simp [implI, ID.Alg.gen, ID.Alg.prove1]
theorem m_verify1 : (implI P p ℓ t).machine ID.Alg.verify1 =
    machB ℓ (setupV1 P p) coreN (postV1 P ℓ) (nInI P p ℓ) := by
  simp [implI, ID.Alg.gen, ID.Alg.prove1, ID.Alg.verify1]
theorem m_prove2 : (implI P p ℓ t).machine ID.Alg.prove2 =
    machB 0 (setupP2I P p ℓ) coreP2 (postP2 P) (nInI P p ℓ) := by
  simp [implI, ID.Alg.gen, ID.Alg.prove1, ID.Alg.verify1, ID.Alg.prove2]
theorem m_verify2 : (implI P p ℓ t).machine ID.Alg.verify2 =
    machB 0 (setupV2 P p ℓ) coreV postV (nInI P p ℓ) := by
  simp [implI, ID.Alg.gen, ID.Alg.prove1, ID.Alg.verify1, ID.Alg.prove2, ID.Alg.verify2]

/-! ### The laws -/

theorem map_congr_support {α β : Type} (μ : PMF α) (f g : α → β)
    (h : ∀ x ∈ μ.support, f x = g x) : μ.map f = μ.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

theorem law_gen (hv : P.Valid) :
    ID.gen p (implI P p ℓ t) =
      (NumberKit.expSampler P.q t).map fun a => (SchnorrID.vkOf P a, Schnorr.sc P a) := by
  rw [ID.gen, DHImpl.out2_of_run (implI P p ℓ t) ID.Alg.gen _ _
    (BitString.uniformList t) (fun u => Schnorr.grp P (Schnorr.gen P ^ (val u % P.q)).val)
    (fun u => Schnorr.sc P (val u % P.q)) rfl ?_]
  · exact DHImpl.map_coins t P.q (fun a => (SchnorrID.vkOf P a, Schnorr.sc P a))
  · rw [m_gen, run_machB (shape_P1I P p ℓ t)]
    congr 1
    funext u
    exact out_P1 hv _ u

theorem law_prove1 (hv : P.Valid) (sk : List Bool) :
    ID.prove1 p (implI P p ℓ t) sk =
      (NumberKit.expSampler P.q t).map fun b =>
        (Schnorr.grp P (Schnorr.gen P ^ b).val, Schnorr.sc P b) := by
  rw [ID.prove1, DHImpl.out2_of_run (implI P p ℓ t) ID.Alg.prove1 _ _
    (BitString.uniformList t) (fun u => Schnorr.grp P (Schnorr.gen P ^ (val u % P.q)).val)
    (fun u => Schnorr.sc P (val u % P.q)) rfl ?_]
  · exact DHImpl.map_coins t P.q (fun b => (Schnorr.grp P (Schnorr.gen P ^ b).val, Schnorr.sc P b))
  · rw [m_prove1, run_machB (shape_P1I P p ℓ t)]
    congr 1
    funext u
    exact out_P1 hv _ u

theorem law_verify1 (a : ℕ) (u : List Bool) :
    ID.verify1 p (implI P p ℓ t) (SchnorrID.vkOf P a) u =
      (uniformWord ℓ).map fun c => (c, SchnorrID.vstOf (SchnorrID.cutW P u) c) := by
  rw [ID.verify1, DHImpl.out2_of_run (implI P p ℓ t) ID.Alg.verify1 _ _
    (BitString.uniformList ℓ) (fun c => c) (fun c => SchnorrID.vstOf (SchnorrID.cutW P u) c) rfl ?_]
  · rw [m_verify1, run_machB (shape_V1 P p ℓ t)]
    simp only [show ID.paramsWord p = pwI p from rfl]
    refine map_congr_support _ _ _ fun c hc => ?_
    have hcl : c.length = ℓ := SchnorrID.mem_support_uniformWord hc
    have hV : (SchnorrID.vkOf P a).length = P.width := length_grp _
    obtain ⟨h1, h2, -, h20, hgood, hbad⟩ := setup_V1 (p := p) (ℓ := ℓ) _ u c hV
    refine out_V1 _ c _ hcl h1 h2 h20 ?_
    by_cases hu : u.length = P.width
    · obtain ⟨h14, h11⟩ := hgood hu
      refine Or.inl ⟨h14, ?_, ?_⟩
      · rw [h11, SchnorrID.cutW, if_pos hu]
      · rw [SchnorrID.cutW, if_pos hu]; exact hu
    · exact Or.inr ⟨hbad hu, by rw [SchnorrID.cutW, if_neg hu]⟩

theorem len_boundI {rest : List (List Bool)} (h : (encodeTuple rest).length ≤ 8 * P.width +
    4 * ℓ + 8) :
    (encodeTuple (ID.paramsWord p :: rest)).length ≤ nInI P p ℓ + 1 := by
  rw [frame_append, List.length_append, nInI]
  have : (MultiTapeTM.frame (ID.paramsWord p)).length = FpwI p := rfl
  omega

theorem law_prove2 (hv : P.Valid) (a b : ℕ) (ha : a < P.q) (hb : b < P.q) (c : List Bool)
    (hc : c.length = ℓ) :
    ID.prove2 p (implI P p ℓ t) (Schnorr.sc P a) (Schnorr.sc P b) c =
      PMF.pure (Schnorr.sc P ((b + a * Schnorr.cval c) % P.q)) := by
  have hSw := Sw_le hv
  have hSW := Sw_lt_W hv
  refine DHImpl.out1_of_run (implI P p ℓ t) ID.Alg.prove2 _ _ _ rfl ?_
  rw [m_prove2, run_machB (shape_P2I P p ℓ t), BitString.uniformList_zero, PMF.pure_map,
    List.take_of_length_le (len_boundI (by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, length_sc, hc]
      omega))]
  congr 1
  simp only [show ID.paramsWord p = pwI p from rfl]
  obtain ⟨hB, hC, h1, h10, h11, h12⟩ := setup_P2I (p := p) (Schnorr.sc P a) (Schnorr.sc P b) c []
    (length_sc a) (length_sc b) hc
  rw [out_core_P2 hv _ hB hC (by rw [h10]; exact length_pad_app (length_sc a) hSW.le)
    (by rw [h10, val_pad_app, val_sc hv ha]; exact ha)
    (by rw [h11]; exact length_pad_app (length_sc b) hSW.le)
    (by rw [h11, val_pad_app, val_sc hv hb]; exact hb), h1, h10, h11, h12, val_pad_app,
    val_pad_app, val_sc hv ha, val_sc hv hb, ← cval_eq_val, ← sc_eq]
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]

open Classical in
theorem law_verify2 (hv : P.Valid) (a : ℕ) (u c z : List Bool) (hc : c.length = ℓ) :
    ∀ o ∈ (ID.verify2 p (implI P p ℓ t) (SchnorrID.vkOf P a)
      (SchnorrID.vstOf (SchnorrID.cutW P u) c) z).support,
      (o = encBit true ↔ Schnorr.Acc P (Schnorr.gen P ^ a).val u c z) := by
  set U := SchnorrID.cutW P u
  have hrun : ((implI P p ℓ t).machine ID.Alg.verify2).run
      (encodeTuple (ID.paramsWord p :: [SchnorrID.vkOf P a, SchnorrID.vstOf U c, z])) =
      PMF.pure (encodeTuple [[decide (Schnorr.Acc P (Schnorr.gen P ^ a).val U c z)]]) := by
    rw [m_verify2, run_machB (shape_V2 P p ℓ t), BitString.uniformList_zero, PMF.pure_map]
    refine congrArg PMF.pure ?_
    simp only [show ID.paramsWord p = pwI p from rfl]
    rw [out_V2 hv a U c z hc, Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_nil]
  intro o ho
  rw [ID.verify2, DHImpl.out1_of_run (implI P p ℓ t) ID.Alg.verify2 _ _ _ rfl hrun,
    PMF.support_pure, Set.mem_singleton_iff] at ho
  subst ho
  rw [← SchnorrID.acc_cutW P _ u c z, encBit]
  by_cases h : Schnorr.Acc P (Schnorr.gen P ^ a).val U c z
  · simp [h]; exact h
  · simp [h]; exact h

/-- **The implementation has the laws `LawsC`** (with `t` coins per sampled exponent). -/
theorem lawsC (hv : P.Valid) : SchnorrID.LawsC P p ℓ t (implI P p ℓ t) where
  gen := law_gen hv
  prove1 := fun _ _ => law_prove1 hv _
  verify1 := law_verify1
  prove2 := fun a b ha hb c hc => law_prove2 hv a b ha hb c hc
  verify2 := fun a u c z hc => law_verify2 hv a u c z hc

/-! ### The cost -/

theorem size_coreN : coreN.size ≤ 62000 := by simp [coreN, Prog.size, Prim.pad]

/-- The constant of the cost bound. -/
def costCI : ℕ := 5 * 8018 * 160 ^ 4 + 5 * 1038 * 3 ^ 42 * 70000 ^ 2

/-- The degree of the cost bound. -/
def dI : ℕ := 4

/-- **The cost of the implementation** is at most `costCI · (w + t + ℓ + λ + 1)^4`. -/
theorem cost_le (hv : P.Valid) :
    ID.cost (implI P p ℓ t) ≤ costCI * (P.width + t + ℓ + p.secBits + 1) ^ dI := by
  set X := P.width + t + ℓ + p.secBits + 1 with hX
  have hF := FpwI_eq p
  have hS := Sw_le hv
  have hY : nInI P p ℓ + AbdI P p ℓ t + BbdI P ℓ + 2 ≤ 160 * X := by
    simp only [nInI, AbdI, BbdI]; omega
  have hZ : 60 * AbdI P p ℓ t + 60 * BbdI P ℓ + 62000 + nInI P p ℓ + 5 ≤ 70000 * X := by
    simp only [nInI, AbdI, BbdI]; omega
  have c1 := mach_cost_le (shape_P1I P p ℓ t) size_coreP1 _ _ _ hY hZ
  have c2 := mach_cost_le (shape_V1 P p ℓ t) size_coreN _ _ _ hY hZ
  have c3 := mach_cost_le (shape_P2I P p ℓ t) size_coreP2 _ _ _ hY hZ
  have c4 := mach_cost_le (shape_V2 P p ℓ t) size_coreV _ _ _ hY hZ
  have e0 : (implI P p ℓ t).machine 0 = machB t (setupC P) coreP1 (postP1 P) (nInI P p ℓ) := m_gen
  have e1 : (implI P p ℓ t).machine 1 = machB t (setupC P) coreP1 (postP1 P) (nInI P p ℓ) :=
    m_prove1
  have e2 : (implI P p ℓ t).machine 2 = machB ℓ (setupV1 P p) coreN (postV1 P ℓ) (nInI P p ℓ) :=
    m_verify1
  have e3 : (implI P p ℓ t).machine 3 = machB 0 (setupP2I P p ℓ) coreP2 (postP2 P) (nInI P p ℓ) :=
    m_prove2
  have e4 : (implI P p ℓ t).machine 4 = machB 0 (setupV2 P p ℓ) coreV postV (nInI P p ℓ) :=
    m_verify2
  rw [ID.cost, Fin.sum_univ_five, e0, e1, e2, e3, e4, dI]
  have p1 : (160 * X) ^ 4 = 160 ^ 4 * X ^ 4 := by ring
  have p2 : (70000 * X) ^ 2 ≤ 70000 ^ 2 * X ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q2 : 1038 * 3 ^ 42 * (70000 * X) ^ 2 ≤ 1038 * 3 ^ 42 * (70000 ^ 2 * X ^ 4) :=
    Nat.mul_le_mul_left _ p2
  rw [p1] at c1 c2 c3 c4
  unfold costCI
  nlinarith

end IDImpl

/-- **`Foundations.SchnorrID.machines_existC`**, proved: explicit machines with the laws `LawsC`
and cost at most `costCI · (w + t + ℓ + λ + 1)^4`. -/
theorem machines_existC :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ impl : Impl ID.sig, SchnorrID.LawsC P p ℓ t impl ∧
        ID.cost impl ≤ C * (P.width + t + ℓ + p.secBits + 1) ^ d :=
  ⟨IDImpl.costCI, IDImpl.dI, fun P p ℓ t hv _ =>
    ⟨IDImpl.implI P p ℓ t, IDImpl.lawsC hv, IDImpl.cost_le hv⟩⟩

end Foundations.SchnorrIDM
