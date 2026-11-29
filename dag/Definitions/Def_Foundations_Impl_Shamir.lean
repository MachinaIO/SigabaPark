import Definitions.Def_Foundations_SecretSharing
import Definitions.Def_Foundations_Shamir_Progs

/-!
# Shamir's secret sharing over `GF(2^k)` as an explicit implementation of `SecretSharing`

Boneh–Shoup (v0.6), Section 22.1.1 (p. 927): Shamir's `t`-out-of-`N` scheme. `G(N, t, α)` draws a
random polynomial `f` of degree `< t` with `f(0) = α` and outputs the shares `f(x_1), …, f(x_N)`;
`C(J, {f(x_j)}_{j ∈ J})` recovers `α = f(0)` by Lagrange interpolation at `0`. This file gives an
implementation of `SecretSharing` (Definitions 22.1, 22.2) as explicit machines with an explicit
cost; correctness and perfect privacy are proved in the solution of the theorem node
`Foundations.Shamir.secretSharing_spec`, from the lemmas here.

**The field: `GF(2^k)`, not `ℤ_q`.** The book works over `ℤ_q`. A machine (`Machine.run`) flips
fair coins and is stopped by its clock, so every output probability is a dyadic rational. For
Shamir's scheme over `ℤ_q` with `t ≥ 2`, perfect privacy at a single index `J = {j}` asks that the
law of the share `α + ∑ a_m x_j^m` be the same for every `α`, i.e. invariant under every translation
of `ℤ_q`, i.e. uniform on `ℤ_q`: its point probabilities are `1/q`, not dyadic for an odd `q`. So
Shamir's scheme over `ℤ_q` (`q` an odd prime, `t ≥ 2`) has **no** implementation satisfying `Secure`
in this machine model; a sampler that is only close to uniform (truncated rejection, reduction of
a long word) gives statistical, not perfect, privacy, and a structured non-uniform sampler breaks
privacy outright. (This argument is not formalized here; note that it is specific to Shamir's
construction: other perfect schemes over a secret space of odd size exist with dyadic laws.) The
construction is therefore over `GF(2^k)`, where `k` fair coins give an exactly uniform element: the
same polynomial scheme, the field being Mathlib's `GaloisField 2 k`.

**Parameters** (`Setup`): `k`, `N`, `t` with `0 < t ≤ N < 2^k` (`N` distinct nonzero points exist).
The secret space `space` is `GF(2^k)` encoded by its `k` coordinates in a fixed `ZMod 2`-basis `B`
(`basis`, Mathlib's `Module.finBasisOfFinrankEq`), with the description `1^k`; the primitive's
parameters are `params = (N, t)`. The evaluation point of index `i` is `x_i = pt B i`, the element
whose coordinates are the binary digits of `i`.

**Arithmetic by constants.** Every multiplication in the scheme is by a constant fixed by the
parameters (`x_i^e` in `G`; the Lagrange factors `(x_j - x_i)⁻¹ (-x_i)` in `C`), and multiplication
by a constant is `ZMod 2`-linear. So both machines only XOR constant words, selected by bits
(`cxP`): the constants are the words `bits B (B_b · c)` (`cstG`, `cstC`), hard-wired in the
program (they are well-defined words; their values do not enter the cost).

**Machines.** Both are loop-free, unrolled tape programs (`Def_Foundations_Shamir_Progs`) after a
parser of the input tuple, compiled with `Kit.machineC` and a closed-form clock.

* `G` (`machineG`, 8 tapes): parse `encodeTuple [pw, α]`; draw `m = (t - 1) k` fair coins `u` (the
  coefficients `a_1, …, a_{t-1}`); for `i = 1 … N` append `frame (shareW α u i)`, where
  `shareW α u i = cxorW (bits α) u (cstG i) = bits (α + ∑_m a_m x_i^m)` (`shareW_eq`); frame the
  tuple. Law (`share_eq`): `G(N, t, α) = (uniformList m).map (sharesWord α)`.
* `C` (`machineC`, 10 tapes): parse `encodeTuple [pw, encFinset J, encodeTuple ys]`; compute the
  membership bits `[i ∈ J | i = 1 … N]` (`memP`); for every member `j` in increasing order read the
  next share `y` and XOR `y · ∏_{i ∈ J, i ≠ j} (x_j - x_i)⁻¹ (-x_i)` into the accumulator
  (`outerP`, `innerP`); frame it. For `J ⊆ {1, …, N}` with `|J| = t` and `t` shares of `k` bits
  (`combine_eq`): `C(J, ys) = pure (combW J ys)`.

**Correctness and privacy on words.** `combW_shares`: for `|J| = t`,
`combW J [shareW α u j | j ∈ J] = bits α` (Lagrange, `lagrange_combine`). `exists_shift_word`: for
`|J| = t - 1` and secrets `α, α'`, some word `d` of `m` bits has `shareW α u j = shareW α' (u ⊕ d) j`
for all coins `u` and `j ∈ J` (`exists_shift`); since `u ↦ u ⊕ d` preserves the uniform law, the
shares in `J` of `α` and `α'` have the same law.

**Cost** (`Ncost`, `cost_le`). With `m = (t - 1) k`, `nG = 4N + 4t + 6k + 8` (the length of the input
of `G`), `nC = 4N + 8t + 4k + 4tN + 4tk + 9` (a bound on the input of `C` for `|J| = t`):

* primitives of the loop-free parts: `pcG1 = 3m + 1` (coins),
  `pcG2 = N (m (k + 5) + 3k + 5) + 1` (shares), and for `C`, with `Q = k (k + 5) + k + 6` and
  `R = 3k + 9 + N Q`: `pcC = N (5N + 8) + 5N + 4 + (k + 1) + 1 + N R + 1`;
* clocks: `clockG n = (2n + 2) + timeG n + (2 lenG n + 2)` with
  `timeG n = unfrT n + (4n + 5) + unfrT (2n) + pcG1 (2 (4n + pcG1) + 5)
   + pcG2 (2 (4n + pcG1 + pcG2) + 5) + frT (4n + pcG1 + pcG2)`, `lenG n = 3 (4n + pcG1 + pcG2) + 1`,
  and `clockC n = (2n + 2) + timeC n + (2 lenC n + 2)` with
  `timeC n = unfrT n + (4n + 5) + unfrT (2n) + unfrT (4n) + pcC (2 (8n + pcC) + 5) + frT (8n + pcC)`,
  `lenC n = 3 (8n + pcC) + 1` (`unfrT`, `frT` are the library's quadratic bounds of the frame reader
  and framer, about `20 M²`);
* description lengths: `descLenB k S = 6 (S + 4) 3^k (4 + 4k + size (S + 4))` with the state bounds
  `sizeG = 1153 + 60 pcG1 + 60 pcG2` (8 tapes) and `sizeC = 1530 + 60 pcC` (10 tapes);
* `Ncost = clockG nG + clockC nC + descLenB 8 sizeG + descLenB 10 sizeC`.

So the cost is polynomial: about `2 pcG2² ≈ 2 N² t² k⁴` steps for `G` and `2 pcC² ≈ 2 N⁴ k⁴`
steps for `C` (each primitive sweeps the tapes once; a loop-free program is charged its number of
primitives times the tape length), plus `O(3^10 · N² k² · log)` bits of description.

**Registry.** No assumption is needed: the submission has no premises (`submission R` for every
registry `R`).
-/

set_option linter.unusedSimpArgs false

namespace Foundations

namespace Shamir

open SigabaNeo SigabaNeo.Tape Cslib Turing

/-! ### Parameters, field, secret space -/

/-- The parameters of the construction: the field `GF(2^k)`, `N` shares, threshold `t`, with
`0 < t ≤ N < 2^k` (so that `N` distinct nonzero evaluation points exist). -/
structure Setup where
  /-- The field is `GF(2^k)`. -/
  k : ℕ
  /-- `N`: the number of shares. -/
  N : ℕ
  /-- `t`: the threshold. -/
  t : ℕ
  /-- `0 < t`. -/
  t_pos : 0 < t
  /-- `t ≤ N`. -/
  t_le : t ≤ N
  /-- `N < 2^k`. -/
  N_lt : N < 2 ^ k

namespace Setup

variable (S : Setup)

theorem k_ne_zero : S.k ≠ 0 := by
  intro h
  have h1 := S.N_lt
  have h2 := S.t_pos
  have h3 := S.t_le
  rw [h, pow_zero] at h1
  omega

/-- The field `GF(2^k)`. -/
abbrev Fld : Type := GaloisField 2 S.k

/-- A `ZMod 2`-basis of `GF(2^k)` (the bits of a field element are its coordinates). -/
noncomputable def basis : Module.Basis (Fin S.k) (ZMod 2) S.Fld :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 S.k_ne_zero)

/-- The secret space: `GF(2^k)`, encoded by the `k` coordinates in `basis`, described by `1^k`. -/
noncomputable def space : SecretSharing.SecretSpace where
  Z := S.Fld
  encZ := ⟨bits S.basis, bits_injective S.basis⟩
  desc := unary S.k

/-- The parameters of the primitive: `N` shares, threshold `t`. -/
def params : SecretSharing.Params := ⟨S.N, S.t, S.t_pos, S.t_le⟩

/-- The number of coins of the share algorithm: `t - 1` coefficients of `k` bits. -/
def m : ℕ := (S.t - 1) * S.k

/-- The constants of the share of index `i`: the words `B_b · x_i^e` for `e = 1 … t - 1`,
`b < k`. -/
noncomputable def cstG (i : ℕ) : List (List Bool) :=
  (csG S.basis (pt S.basis i : S.Fld) (S.t - 1) 1).map (bits S.basis)

/-- The Lagrange factor `(x_j - x_i)⁻¹ (-x_i)`. -/
noncomputable def lc (j i : ℕ) : S.Fld := (pt S.basis j - pt S.basis i)⁻¹ * -pt S.basis i

/-- The constants of a multiplication by the Lagrange factor `lc j i`. -/
noncomputable def cstC (j i : ℕ) : List (List Bool) := (blockC S.basis (S.lc j i)).map (bits S.basis)

theorem cstG_spec (i : ℕ) : (S.cstG i).length = S.m ∧ ∀ c ∈ S.cstG i, c.length = S.k := by
  refine ⟨by simp [cstG, m], fun c hc => ?_⟩
  simp only [cstG, List.mem_map] at hc
  obtain ⟨x, -, rfl⟩ := hc
  exact length_bits _ _

theorem cstC_spec (j i : ℕ) : (S.cstC j i).length = S.k ∧ ∀ c ∈ S.cstC j i, c.length = S.k := by
  refine ⟨by simp [cstC], fun c hc => ?_⟩
  simp only [cstC, List.mem_map] at hc
  obtain ⟨x, -, rfl⟩ := hc
  exact length_bits _ _

/-! ### The share machine -/

/-- Tapes `0` (source), `1` (destination), `3` (counter), `4` (flag) of the frame reader. -/
def eK8 : Fin 4 ↪ Fin 8 := ⟨![0, 1, 3, 4], by decide⟩

/-- Tapes `0` (word), `3` (counter), `4` (scratch) of the framer. -/
def eF8 : Fin 3 ↪ Fin 8 := ⟨![0, 3, 4], by decide⟩

/-- Parse `encodeTuple [pw, α]`: `α` onto tape `1`. -/
def parseG : XProg 8 :=
  .seq (.frame eK8 (.prog Prog.unfrP)) (.seq (.prog (.prim (.clear 1))) (.frame eK8 (.prog Prog.unfrP)))

/-- Draw the `m` coins onto tape `2`. -/
def coinsG : Prog 8 := coinsLF 2 7 S.m

/-- The shares: for `i = 1 … N`, `frame (cxorW α coins (cstG i))` appended to tape `0`. -/
noncomputable def coreG : Prog 8 := shareLoop 0 1 2 5 6 7 3 3 S.k S.cstG (List.range' 1 S.N)

/-- **The program of `G`**: parse, draw the coins, compute the shares, frame the output. -/
noncomputable def progG : XProg 8 :=
  .seq parseG (.seq (.prog S.coinsG) (.seq (.prog S.coreG) (.frame eF8 (.prog Prog.frP))))

/-- The share of index `i` of `α` (as a word) for the coins `u`. -/
noncomputable def shareW (α : S.Fld) (u : List Bool) (i : ℕ) : List Bool :=
  cxorW (bits S.basis α) u (S.cstG i)

/-- The output variable `shares` of `G` for the coins `u`. -/
noncomputable def sharesWord (α : S.Fld) (u : List Bool) : List Bool :=
  encodeTuple ((List.range' 1 S.N).map (S.shareW α u))

theorem xlaw_seq {k : ℕ} (p q : XProg k) (s : Store k) :
    (XProg.seq p q).law s = (p.law s).bind q.law := by
  simp only [XProg.law, XProg.denote, ProbComp.eval_bind]
  rfl

theorem run_parseG (pw a : List Bool) :
    Prog.run (XProg.flat parseG) (inputStore 0 (encodeTuple [pw, a])) =
      Function.update (fun _ => []) 1 a := by
  have hK : Function.Injective (eK8 : Fin 4 → Fin 8) := eK8.injective
  simp only [parseG, XProg.flat, Prog.run_seq]
  set s0 := inputStore (0 : Fin 8) (encodeTuple [pw, a]) with hs0
  have r1 := Kit.run_map_unfrP hK s0 pw (encodeTuple [a])
    (by simp [hs0, inputStore, eK8, Tape.Prog.encodeTuple_cons])
    (by simp [hs0, inputStore, eK8])
  rw [r1, Prog.run_prim]
  have r2 := Kit.run_map_unfrP hK (Prim.apply (.clear 1) (Function.update (Function.update
    (Function.update s0 (eK8 0) (encodeTuple [a])) (eK8 1) (s0 (eK8 1) ++ pw)) (eK8 2) [])) a []
    (by simp [Prim.apply, eK8, Tape.Prog.encodeTuple_single])
    (by simp [Prim.apply, eK8, hs0, inputStore])
  rw [r2]
  funext t
  fin_cases t <;> simp [Prim.apply, eK8, hs0, inputStore, Function.update_apply]

theorem coinFree_parseG : parseG.CoinFree := rfl

theorem coinFree_restG : (XProg.seq (.prog S.coreG) (.frame eF8 (.prog Prog.frP))).CoinFree := by
  have h := cf_shareLoop (O := (0 : Fin 8)) (A := 1) (R := 2) (S := 5) (W := 6) (F := 7) (K := 3)
    (G := 3) S.k S.cstG (List.range' 1 S.N)
  simp only [XProg.CoinFree, XProg.coinFreeB, Bool.and_eq_true]
  exact ⟨h, rfl⟩

/-- **The law of the program of `G`** on `encodeTuple [pw, bits α]`: tape `0` ends with
`encodeTuple [sharesWord α u]` for `m` uniform coins `u`. -/
theorem law_progG (pw : List Bool) (α : S.Fld) :
    (S.progG.law (inputStore 0 (encodeTuple [pw, bits S.basis α]))).map (fun s => s 0) =
      (BitString.uniformList S.m).map fun u => encodeTuple [S.sharesWord α u] := by
  rw [progG, xlaw_seq, Kit.law_eq_run_flat_of_coinFree _ coinFree_parseG, PMF.pure_bind,
    run_parseG, xlaw_seq, XProg.law_prog, coinsG, law_coinsLF (by decide) _ _ (by simp),
    PMF.bind_map, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [Kit.law_eq_run_flat_of_coinFree _ S.coinFree_restG, PMF.pure_map]
  congr 1
  set s1 : Store 8 := Function.update (Function.update (fun _ => []) 1 (bits S.basis α)) 2
    (Function.update (fun _ => []) (1 : Fin 8) (bits S.basis α) 2 ++ u) with hs1
  have hs1A : s1 1 = bits S.basis α := by simp [hs1]
  have hs1R : s1 2 = u := by simp [hs1]
  obtain ⟨h1, h2⟩ := run_shareLoop (O := (0 : Fin 8)) (A := 1) (R := 2) (S := 5) (W := 6) (F := 7)
    (K := 3) 3 (by decide) S.k S.cstG (List.range' 1 S.N) s1 (by rw [hs1A]; exact length_bits _ _)
  have hF : Function.Injective (eF8 : Fin 3 → Fin 8) := eF8.injective
  simp only [XProg.flat, Prog.run_seq]
  rw [show S.coreG = shareLoop 0 1 2 5 6 7 3 3 S.k S.cstG (List.range' 1 S.N) from rfl]
  rw [Kit.run_map_frP hF _ (by
    rw [show eF8 2 = 4 from rfl, h2 4 (by decide)]
    simp [hs1])]
  simp only [show eF8 0 = 0 from rfl, show eF8 1 = 3 from rfl]
  rw [Function.update_of_ne (by decide), Function.update_self]
  rw [h1, hs1A, hs1R]
  simp [hs1, sharesWord, Tape.Prog.encodeTuple_single]
  rfl

/-! ### The combine machine -/

/-- Tapes `0` (source), `1` (destination), `3` (counter), `4` (flag) of the frame reader. -/
def eK10 : Fin 4 ↪ Fin 10 := ⟨![0, 1, 3, 4], by decide⟩

/-- Tapes `0` (source), `2` (destination), `3` (counter), `4` (flag) of the frame reader. -/
def eM10 : Fin 4 ↪ Fin 10 := ⟨![0, 2, 3, 4], by decide⟩

/-- Tapes `0` (word), `3` (counter), `4` (scratch) of the framer. -/
def eF10 : Fin 3 ↪ Fin 10 := ⟨![0, 3, 4], by decide⟩

/-- Parse `encodeTuple [pw, J, sharesJ]`: `J` onto tape `1`, `sharesJ` onto tape `2`. -/
def parseC : XProg 10 :=
  .seq (.frame eK10 (.prog Prog.unfrP)) (.seq (.prog (.prim (.clear 1)))
    (.seq (.frame eK10 (.prog Prog.unfrP)) (.frame eM10 (.prog Prog.unfrP))))

/-- The membership bits of `J` on tape `8` (`memP`), then the Lagrange sum on tape `0`
(`outerP`, membership bits copied to tape `9`). -/
noncomputable def coreC : Prog 10 :=
  .seq (memP 1 5 6 7 8 3 S.N) (.seq (Prog.putW 0 (List.replicate S.k false))
    (.seq (.prim (.copy 9 8)) (outerP 9 1 2 5 6 7 3 0 8 3 S.k S.cstC S.N (List.range' 1 S.N))))

/-- **The program of `C`**: parse, compute, frame the output. -/
noncomputable def progC : XProg 10 :=
  .seq parseC (.seq (.prog S.coreC) (.frame eF10 (.prog Prog.frP)))

/-- The membership bits `[i ∈ J | i = 1 … N]`. -/
def membs (J : Finset ℕ) : List Bool :=
  (List.range' 1 S.N).map fun i => decide (i ∈ J.sort (· ≤ ·))

/-- The output variable `α` of `C` on `J` and the shares `ys`. -/
noncomputable def combW (J : Finset ℕ) (ys : List (List Bool)) : List Bool :=
  outerSem S.k S.cstC S.N (S.membs J) (List.replicate S.k false) ys (List.range' 1 S.N) (S.membs J)

theorem run_parseC (pw Jw yw : List Bool) :
    Prog.run (XProg.flat parseC) (inputStore 0 (encodeTuple [pw, Jw, yw])) =
      Function.update (Function.update (fun _ => []) 1 Jw) 2 yw := by
  have hK : Function.Injective (eK10 : Fin 4 → Fin 10) := eK10.injective
  have hM : Function.Injective (eM10 : Fin 4 → Fin 10) := eM10.injective
  simp only [parseC, XProg.flat, Prog.run_seq]
  set s0 := inputStore (0 : Fin 10) (encodeTuple [pw, Jw, yw]) with hs0
  have r1 := Kit.run_map_unfrP hK s0 pw (encodeTuple [Jw, yw])
    (by simp [hs0, inputStore, eK10, Tape.Prog.encodeTuple_cons])
    (by simp [hs0, inputStore, eK10])
  rw [r1, Prog.run_prim]
  set s1 := Prim.apply (.clear 1) (Function.update (Function.update
    (Function.update s0 (eK10 0) (encodeTuple [Jw, yw])) (eK10 1) (s0 (eK10 1) ++ pw)) (eK10 2) [])
    with hs1
  have r2 := Kit.run_map_unfrP hK s1 Jw (encodeTuple [yw])
    (by simp [hs1, Prim.apply, eK10, Tape.Prog.encodeTuple_cons])
    (by simp [hs1, Prim.apply, eK10, hs0, inputStore])
  rw [r2]
  set s2 := Function.update (Function.update (Function.update s1 (eK10 0) (encodeTuple [yw]))
    (eK10 1) (s1 (eK10 1) ++ Jw)) (eK10 2) [] with hs2
  have r3 := Kit.run_map_unfrP hM s2 yw []
    (by simp [hs2, eK10, eM10, Tape.Prog.encodeTuple_single])
    (by simp [hs2, hs1, Prim.apply, eK10, eM10, hs0, inputStore])
  rw [r3]
  funext t
  fin_cases t <;> simp [hs2, hs1, Prim.apply, eK10, eM10, hs0, inputStore, Function.update_apply]

theorem coinFree_coreC : S.coreC.CoinFree :=
  cf_seq (cf_memP S.N) (cf_seq (Prog.coinFree_putW _ _) (cf_seq (cf_prim _) (cf_outerP _ _ _ _)))

theorem coinFree_progC : S.progC.CoinFree := by
  simp only [progC, XProg.CoinFree, XProg.coinFreeB, Bool.and_eq_true]
  exact ⟨rfl, S.coinFree_coreC, rfl⟩

theorem sort_spec (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) :
    (J.sort (· ≤ ·)).Pairwise (· < ·) ∧ ∀ x ∈ J.sort (· ≤ ·), 1 ≤ x ∧ x ≤ S.N := by
  refine ⟨(Finset.sortedLT_sort J).pairwise, fun x hx => ?_⟩
  rw [Finset.mem_sort] at hx
  simpa using hJ hx

/-- **The run of the program of `C`** on `encodeTuple [pw, encFinset J, encodeTuple ys]` for
`J ⊆ {1, …, N}` and shares of `k` bits: tape `0` ends with `encodeTuple [combW J ys]`. -/
theorem run_progC (pw : List Bool) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N)
    (ys : List (List Bool)) (hys : ∀ y ∈ ys, y.length = S.k) :
    Prog.run (XProg.flat S.progC) (inputStore 0 (encodeTuple [pw, encFinset J, encodeTuple ys])) 0 =
      encodeTuple [S.combW J ys] := by
  simp only [progC, XProg.flat, Prog.run_seq]
  rw [run_parseC]
  set s0 : Store 10 := Function.update (Function.update (fun _ => []) 1 (encFinset J)) 2
    (encodeTuple ys) with hs0
  obtain ⟨hL1, hL2⟩ := S.sort_spec J hJ
  -- the membership bits
  obtain ⟨m1, m2⟩ := run_memP (Jw := (1 : Fin 10)) (H := 5) (C := 6) (F := 7) (M := 8) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (J.sort (· ≤ ·)) S.N hL1 hL2 s0 (by simp [hs0, encFinset])
    (by simp [hs0]) (by simp [hs0])
  set s1 := Prog.run (memP 1 5 6 7 8 3 S.N) s0 with hs1
  -- the accumulator and the copy of the bits
  set s2 := Prog.run (.prim (.copy 9 8)) (Prog.run (Prog.putW 0 (List.replicate S.k false)) s1)
    with hs2
  have s2M : s2 8 = S.membs J := by
    simp [hs2, Prog.run_putW, Prog.run_prim, Prim.apply, m1, membs]
  have s2M2 : s2 9 = S.membs J := by
    simp [hs2, Prog.run_putW, Prog.run_prim, Prim.apply, m1, membs]
  have s2Y : s2 2 = encodeTuple ys := by
    simp [hs2, Prog.run_putW, Prog.run_prim, Prim.apply, m2 2 (by decide), hs0]
  have s2A : s2 0 = List.replicate S.k false := by
    simp [hs2, Prog.run_putW, Prog.run_prim, Prim.apply]
  have s24 : s2 4 = [] := by
    simp [hs2, Prog.run_putW, Prog.run_prim, Prim.apply, m2 4 (by decide), hs0]
  obtain ⟨o1, o2⟩ := run_outerP (M2 := (9 : Fin 10)) (Z := 1) (Y := 2) (V := 5) (R0 := 6) (F := 7)
    (K := 3) (ACC := 0) (M := 8) 3 (by decide) S.k S.cstC S.N (S.membs J) (by simp [membs])
    (List.range' 1 S.N) ys hys s2 s2M (by rw [s2M2]; simp [membs]) s2Y
  have hcore : Prog.run S.coreC s0 =
      Prog.run (outerP 9 1 2 5 6 7 3 0 8 3 S.k S.cstC S.N (List.range' 1 S.N)) s2 := rfl
  rw [hcore]
  have hF : Function.Injective (eF10 : Fin 3 → Fin 10) := eF10.injective
  rw [Kit.run_map_frP hF _ (by rw [show eF10 2 = 4 from rfl, o2 4 (by decide), s24])]
  simp only [show eF10 0 = 0 from rfl, show eF10 1 = 3 from rfl]
  rw [Function.update_of_ne (by decide), Function.update_self, o1, s2A, s2M2,
    Tape.Prog.encodeTuple_single]
  rfl

/-! ### Clocks -/

/-- A loop-free program with at most `P` primitives: from tapes at most `M` long, at most
`P (2 (M + P) + 5)` steps, tapes at most `M + P` long. -/
theorem xubp_loopFree {k : ℕ} (p : Prog k) (hp : p.LoopFree) {P : ℕ} (hP : Prog.pcount p ≤ P)
    (M : ℕ) : Kit.XUBP (.prog p) M (P * (2 * (M + P) + 5)) (M + P) := fun ℓ hℓ =>
  ⟨(Prog.timeBoundT_le_pcount p hp ℓ hℓ).trans (Nat.mul_le_mul hP (by omega)),
    fun t => (Prog.lenBoundT_le_pcount p hp ℓ hℓ t).trans (by omega)⟩

/-- The number of primitives of the coins of `G`. -/
def pcG1 : ℕ := 3 * S.m + 1

/-- The number of primitives of the shares of `G`. -/
def pcG2 : ℕ := S.N * shareP S.k S.m + 1

/-- A bound on the number of primitives of the core of `C`. -/
def pcC : ℕ := (S.N * (5 * S.N + 8) + 5 * S.N + 4) + ((S.k + 1) + (1 + (S.N * outerR S.k S.N + 1)))

/-- The time bound of the program of `G` from tapes at most `n` long. -/
def timeG (n : ℕ) : ℕ :=
  (Prog.unfrT n + ((2 * (2 * n + 1) + 3) + Prog.unfrT (2 * n))) +
    (S.pcG1 * (2 * (2 * (2 * n) + S.pcG1) + 5) +
      (S.pcG2 * (2 * (2 * (2 * n) + S.pcG1 + S.pcG2) + 5) +
        Prog.frT (2 * (2 * n) + S.pcG1 + S.pcG2)))

/-- The final tape bound of the program of `G`. -/
def lenG (n : ℕ) : ℕ := 3 * (2 * (2 * n) + S.pcG1 + S.pcG2) + 1

/-- **The clock of `G`** for inputs at most `n` long. -/
def clockG (n : ℕ) : ℕ := (2 * n + 2) + S.timeG n + (2 * S.lenG n + 2)

theorem xubp_progG (n : ℕ) : Kit.XUBP S.progG n (S.timeG n) (S.lenG n) := by
  have h1 := Kit.xubp_frame eK8 (Kit.xubp_prog (Prog.ubp_unfrP n)) (by omega)
  have h2 := Kit.xubp_prog (k := 8) (Prog.ubp_prim0 (.clear 1) rfl (2 * n))
  have h3 := Kit.xubp_frame eK8 (Kit.xubp_prog (Prog.ubp_unfrP (2 * n))) (by omega)
  have h4 := xubp_loopFree S.coinsG (lf_coinsLF _) (le_of_eq (pcount_coinsLF _)) (2 * (2 * n))
  have h5 := xubp_loopFree S.coreG (lf_shareLoop _ _ _) (le_of_eq (pcount_shareLoop S.k S.m S.cstG
    S.cstG_spec _)) (2 * (2 * n) + S.pcG1)
  have h6 := Kit.xubp_frame eF8 (Kit.xubp_prog (Prog.ubp_frP (2 * (2 * n) + S.pcG1 + S.pcG2)))
    (by omega)
  rw [List.length_range'] at h5
  exact h1.seq (h2.seq h3) |>.seq (h4.seq (h5.seq h6))

theorem wf_progG : S.progG.WF :=
  ⟨⟨Prog.wf_unfrP, trivial, Prog.wf_unfrP⟩, wf_of_loopFree (lf_coinsLF _),
    wf_of_loopFree (lf_shareLoop _ _ _), Prog.wf_frP⟩

/-- The time bound of the program of `C` from tapes at most `n` long. -/
def timeC (n : ℕ) : ℕ :=
  (Prog.unfrT n + ((2 * (2 * n + 1) + 3) + (Prog.unfrT (2 * n) + Prog.unfrT (2 * (2 * n))))) +
    (S.pcC * (2 * (2 * (2 * (2 * n)) + S.pcC) + 5) + Prog.frT (2 * (2 * (2 * n)) + S.pcC))

/-- The final tape bound of the program of `C`. -/
def lenC (n : ℕ) : ℕ := 3 * (2 * (2 * (2 * n)) + S.pcC) + 1

/-- **The clock of `C`** for inputs at most `n` long. -/
def clockC (n : ℕ) : ℕ := (2 * n + 2) + S.timeC n + (2 * S.lenC n + 2)

theorem lf_coreC : S.coreC.LoopFree :=
  ⟨lf_memP S.N, Prog.loopFree_putW _ _, trivial, lf_outerP _ _ _ _⟩

theorem pcount_coreC_le : Prog.pcount S.coreC ≤ S.pcC := by
  have h := pcount_outerP_le (M2 := (9 : Fin 10)) (Z := 1) (Y := 2) (V := 5) (R0 := 6) (F := 7)
    (K := 3) (ACC := 0) (M := 8) (G := 3) S.k S.cstC S.N S.cstC_spec (List.range' 1 S.N)
  rw [List.length_range'] at h
  simp only [coreC, Prog.pcount, pcount_memP, Prog.pcount_putW, List.length_replicate, pcC]
  omega

theorem xubp_progC (n : ℕ) : Kit.XUBP S.progC n (S.timeC n) (S.lenC n) := by
  have h1 := Kit.xubp_frame eK10 (Kit.xubp_prog (Prog.ubp_unfrP n)) (by omega)
  have h2 := Kit.xubp_prog (k := 10) (Prog.ubp_prim0 (.clear 1) rfl (2 * n))
  have h3 := Kit.xubp_frame eK10 (Kit.xubp_prog (Prog.ubp_unfrP (2 * n))) (by omega)
  have h4 := Kit.xubp_frame eM10 (Kit.xubp_prog (Prog.ubp_unfrP (2 * (2 * n)))) (by omega)
  have h5 := xubp_loopFree S.coreC S.lf_coreC S.pcount_coreC_le (2 * (2 * (2 * n)))
  have h6 := Kit.xubp_frame eF10 (Kit.xubp_prog (Prog.ubp_frP (2 * (2 * (2 * n)) + S.pcC)))
    (by omega)
  exact h1.seq (h2.seq (h3.seq h4)) |>.seq (h5.seq h6)

theorem wf_progC : S.progC.WF :=
  ⟨⟨Prog.wf_unfrP, trivial, Prog.wf_unfrP, Prog.wf_unfrP⟩, wf_of_loopFree S.lf_coreC, Prog.wf_frP⟩

/-! ### The machines and the implementation -/

/-- The length of the input `encodeTuple [pw, α]` of `G`. -/
def nG : ℕ := 4 * S.N + 4 * S.t + 6 * S.k + 8

/-- A bound on the length of the input `encodeTuple [pw, J, sharesJ]` of `C` (`|J| = t`). -/
def nC : ℕ := 4 * S.N + 8 * S.t + 4 * S.k + 4 * S.t * S.N + 4 * S.t * S.k + 9

/-- **The machine of `G`**: `progG` with the clock `clockG nG`, input and output on tape `0`. -/
noncomputable def machineG : Machine := Kit.machineC S.progG 0 0 (S.clockG S.nG)

/-- **The machine of `C`**: `progC` with the clock `clockC nC`, input and output on tape `0`. -/
noncomputable def machineC : Machine := Kit.machineC S.progC 0 0 (S.clockC S.nC)

theorem machineC_deterministic : S.machineC.Deterministic :=
  Kit.deterministic_machineC _ S.coinFree_progC 0 0 _

/-- The implementation: `G` is `machineG`, `C` is `machineC`. -/
noncomputable def impl : Impl SecretSharing.sig where
  machine a := if a = SecretSharing.Alg.share then S.machineG else S.machineC
  deterministic a h := by
    have ha : a ≠ SecretSharing.Alg.share := by
      rintro rfl; simp [SecretSharing.sig, SecretSharing.Alg.share] at h
    simp only [ha, ↓reduceIte]
    exact S.machineC_deterministic

theorem length_paramsWord : (SecretSharing.paramsWord S.space S.params).length =
    2 * S.N + 2 * S.t + 2 * S.k + 3 := by
  simp [SecretSharing.paramsWord, space, params, unary, Tape.Prog.encodeTuple_cons,
    Tape.Prog.encodeTuple_nil, Prog.length_frame]
  ring

theorem length_encodeTuple (xs : List (List Bool)) :
    (encodeTuple xs).length = (xs.map fun x => 2 * x.length + 1).sum := by
  induction xs with
  | nil => simp [Tape.Prog.encodeTuple_nil]
  | cons x xs ih => simp [Tape.Prog.encodeTuple_cons, Prog.length_frame, ih]

theorem sum_le_of_le (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, x ≤ b) : l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons, List.length_cons]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    nlinarith

theorem length_encFinset_le (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) :
    (encFinset J).length ≤ J.card * (2 * S.N + 1) := by
  rw [encFinset, length_encodeTuple, List.map_map]
  have h := sum_le_of_le (((J.sort (· ≤ ·))).map ((fun x => 2 * x.length + 1) ∘ unary))
    (2 * S.N + 1) (by
      intro x hx
      simp only [List.mem_map, Function.comp_apply] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have := (S.sort_spec J hJ).2 j hj
      simp [unary]; omega)
  simpa using h

/-- **The output law of `G`** on `α`: `m` fair coins `u`, then `encodeTuple [sharesWord α u]`. -/
theorem machineG_run (α : S.Fld) :
    S.machineG.run (encodeTuple [SecretSharing.paramsWord S.space S.params, bits S.basis α]) =
      (BitString.uniformList S.m).map fun u => encodeTuple [S.sharesWord α u] := by
  have hx : (encodeTuple [SecretSharing.paramsWord S.space S.params, bits S.basis α]).length ≤
      S.nG := by
    simp only [Tape.Prog.encodeTuple_cons, Tape.Prog.encodeTuple_nil, List.length_append,
      Prog.length_frame, length_paramsWord, length_bits, List.length_nil, nG]
    omega
  rw [machineG, Kit.run_machineC S.progG S.wf_progG 0 0
    ((Kit.totalTimeT_le (S.xubp_progG S.nG) 0 0).trans (le_of_eq (rfl : _ = S.clockG S.nG))) _ hx, law_progG]

/-- **The output of `C`** on `J ⊆ {1, …, N}` with `|J| = t` and `t` shares of `k` bits: the point
mass at `encodeTuple [combW J ys]`. -/
theorem machineC_run (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) (hJt : J.card = S.t)
    (ys : List (List Bool)) (hyt : ys.length = S.t) (hys : ∀ y ∈ ys, y.length = S.k) :
    S.machineC.run (encodeTuple [SecretSharing.paramsWord S.space S.params, encFinset J,
      encodeTuple ys]) = PMF.pure (encodeTuple [S.combW J ys]) := by
  have hJl := S.length_encFinset_le J hJ
  have hyl : (encodeTuple ys).length = ys.length * (2 * S.k + 1) := by
    rw [length_encodeTuple]
    have : ys.map (fun x => 2 * x.length + 1) = ys.map (fun _ => 2 * S.k + 1) :=
      List.map_congr_left fun y hy => by rw [hys y hy]
    rw [this]; simp
  have hx : (encodeTuple [SecretSharing.paramsWord S.space S.params, encFinset J,
      encodeTuple ys]).length ≤ S.nC := by
    simp only [Tape.Prog.encodeTuple_cons, Tape.Prog.encodeTuple_nil, List.length_append,
      Prog.length_frame, length_paramsWord, List.length_nil, nC]
    rw [hyl, hyt]
    rw [hJt] at hJl
    nlinarith
  rw [machineC, Kit.run_machineC S.progC S.wf_progC 0 0
    ((Kit.totalTimeT_le (S.xubp_progC S.nC) 0 0).trans (le_of_eq (rfl : _ = S.clockC S.nC))) _ hx,
    Kit.law_eq_run_flat_of_coinFree _ S.coinFree_progC, PMF.pure_map, S.run_progC _ J hJ ys hys]

/-! ### The algorithm laws -/

theorem outputs_length (a : SecretSharing.Alg) : (SecretSharing.sig a).outputs.length = 1 := by
  unfold SecretSharing.sig; split_ifs <;> rfl

/-- **`G(N, t, α)`**: the law of `sharesWord α u` for `m` fair coins `u`. -/
theorem share_eq (α : S.Fld) :
    SecretSharing.share (Z := S.space) S.params S.impl α =
      (BitString.uniformList S.m).map (S.sharesWord α) := by
  have h := S.machineG_run α
  simp only [SecretSharing.share, out1, Impl.run, impl, ↓reduceIte, outputs_length]
  rw [show S.space.encZ α = bits S.basis α from rfl, h, PMF.map_comp, PMF.map_comp]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [show (1 : ℕ) = [S.sharesWord α u].length from rfl, decodeTuple_encodeTuple]
  rfl

/-- **`C(J, sharesJ)`**: the point mass at `combW J ys`. -/
theorem combine_eq (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) (hJt : J.card = S.t)
    (ys : List (List Bool)) (hyt : ys.length = S.t) (hys : ∀ y ∈ ys, y.length = S.k) :
    SecretSharing.combine (Z := S.space) S.params S.impl J ys = PMF.pure (S.combW J ys) := by
  have hne : SecretSharing.Alg.combine ≠ SecretSharing.Alg.share := by decide
  simp only [SecretSharing.combine, out1, Impl.run, impl, hne, ↓reduceIte, outputs_length]
  rw [S.machineC_run J hJ hJt ys hyt hys, PMF.pure_map, PMF.pure_map]
  rw [show (1 : ℕ) = [S.combW J ys].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem decodeArgs_encodeTuple (xs : List (List Bool)) :
    decodeArgs xs.length (encodeTuple xs) = some xs := by
  have h : ∃ xs' : List (List Bool), xs'.length = xs.length ∧ encodeTuple xs' = encodeTuple xs :=
    ⟨xs, rfl, rfl⟩
  rw [decodeArgs]
  simp only [h, ↓reduceDIte]
  congr 1
  exact encodeTuple_injective (Classical.choose_spec h).2

/-- **The shares indexed by `J`**: for `J ⊆ {1, …, N}`, `G(N, t, α)[J]` is `shareW α u j` for
`j ∈ J` in increasing order. -/
theorem restrict_sharesWord (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) (α : S.Fld)
    (u : List Bool) :
    SecretSharing.restrict S.params J (S.sharesWord α u) =
      some ((J.sort (· ≤ ·)).map (S.shareW α u)) := by
  have h := decodeArgs_encodeTuple ((List.range' 1 S.N).map (S.shareW α u))
  rw [List.length_map, List.length_range'] at h
  rw [SecretSharing.restrict, show S.params.n = S.N from rfl, sharesWord, h, Option.map_some]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj' := (S.sort_spec J hJ).2 j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  omega

/-! ### The words computed by the machines, in the field -/

/-- The share of index `j` is `bits (α + ∑_m a_m x_j^m)`. -/
theorem shareW_eq (α : S.Fld) (u : List Bool) (j : ℕ) :
    S.shareW α u j = bits S.basis (α + lin (csG S.basis (pt S.basis j : S.Fld) (S.t - 1) 1) u) :=
  cxorW_bits S.basis _ α u

/-- The product loop on `bits y` multiplies `y` by the Lagrange factors of the selected indices. -/
theorem innerSem_bits (L : List ℕ) (j : ℕ) : ∀ (is : List ℕ) (y : S.Fld),
    innerSem S.k S.cstC j (bits S.basis y) is (is.map fun i => decide (i ∈ L)) =
      bits S.basis (y * ((is.filter fun i => decide (i ∈ L ∧ i ≠ j)).map (S.lc j)).prod)
  | [], y => by simp [innerSem]
  | i :: is, y => by
    simp only [List.map_cons, innerSem, decide_eq_true_eq]
    by_cases h : i ∈ L ∧ i ≠ j
    · have hm : cxorW (List.replicate S.k false) (bits S.basis y) (S.cstC j i) =
          bits S.basis (y * S.lc j i) := by
        have := mulC_eq S.basis (S.lc j i) (bits S.basis y)
        rw [ofBits_bits] at this
        exact this
      simp only [h, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [hm, innerSem_bits L j is, List.filter_cons_of_pos (by simpa using h),
        List.map_cons, List.prod_cons, mul_assoc]
    · have h'' : ¬(i ≠ j ∧ i ∈ L) := fun h' => h ⟨h'.2, h'.1⟩
      simp only [h'', ↓reduceIte]
      rw [innerSem_bits L j is,
        List.filter_cons_of_neg (by simpa using h)]

/-- The product of the Lagrange factors of index `j` for the members `L` of `1 … N`. -/
noncomputable def lprod (L : List ℕ) (j : ℕ) : S.Fld :=
  (((List.range' 1 S.N).filter fun i => decide (i ∈ L ∧ i ≠ j)).map (S.lc j)).prod

/-- The sum loop on bit encodings: `∑_{j ∈ L} g_j · lprod L j`. -/
theorem outerSem_bits (L : List ℕ) (g : ℕ → S.Fld) : ∀ (is : List ℕ) (a : S.Fld),
    outerSem S.k S.cstC S.N ((List.range' 1 S.N).map fun i => decide (i ∈ L)) (bits S.basis a)
        ((is.filter fun i => decide (i ∈ L)).map fun j => bits S.basis (g j)) is
        (is.map fun i => decide (i ∈ L)) =
      bits S.basis (a + ((is.filter fun i => decide (i ∈ L)).map fun j => g j * S.lprod L j).sum)
  | [], a => by simp [outerSem]
  | j :: is, a => by
    by_cases h : j ∈ L
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons, outerSem]
      simp only [decide_eq_true h, ↓reduceIte, List.headD_cons, List.tail_cons]
      rw [innerSem_bits, ← bits_add, outerSem_bits L g is, List.map_cons, List.sum_cons, add_assoc]
      rfl
    · rw [List.filter_cons_of_neg (by simpa using h), List.map_cons, outerSem]
      simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact outerSem_bits L g is a

theorem filter_range'_sort (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) :
    (List.range' 1 S.N).filter (fun i => decide (i ∈ J.sort (· ≤ ·))) = J.sort (· ≤ ·) := by
  refine List.SortedLT.eq_of_mem_iff ((List.pairwise_lt_range' 1).filter _).sortedLT
    (Finset.sortedLT_sort J) fun x => ?_
  simp only [List.mem_filter, List.mem_range', decide_eq_true_eq, Finset.mem_sort]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    have := hJ h
    simp only [Finset.mem_Icc] at this
    exact ⟨⟨x - 1, by omega, by omega⟩, h⟩

theorem lprod_eq (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) (j : ℕ) :
    S.lprod (J.sort (· ≤ ·)) j = lagr (pt S.basis) J j := by
  classical
  rw [lprod, lagr, ← List.prod_toFinset _ ((List.nodup_range' 1).filter _)]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range', decide_eq_true_eq,
    Finset.mem_sort, Finset.mem_erase]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    have := hJ h1
    simp only [Finset.mem_Icc] at this
    exact ⟨⟨x - 1, by omega, by omega⟩, h1, h2⟩

theorem pt_injOn_J (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) :
    Set.InjOn (pt S.basis : ℕ → S.Fld) J := fun i hi j hj h => by
  have hi' := hJ hi; have hj' := hJ hj
  simp only [Finset.mem_Icc] at hi' hj'
  exact pt_injOn S.basis (by have := S.N_lt; omega) (by have := S.N_lt; omega) h

/-- **Correctness, on words**: from the `t` shares of any `t`-subset `J`, `C` recovers `α`. -/
theorem combW_shares (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) (hJt : J.card = S.t)
    (α : S.Fld) (u : List Bool) :
    S.combW J ((J.sort (· ≤ ·)).map (S.shareW α u)) = bits S.basis α := by
  classical
  set L := J.sort (· ≤ ·) with hL
  set a : List S.Fld := (chunks S.k (S.t - 1) u).map (ofBits S.basis) with ha
  set g : ℕ → S.Fld := fun j => α + powSum a (pt S.basis j) 1 with hg
  have hys : L.map (S.shareW α u) = ((List.range' 1 S.N).filter fun i => decide (i ∈ L)).map
      fun j => bits S.basis (g j) := by
    rw [S.filter_range'_sort J hJ]
    refine List.map_congr_left fun j _ => ?_
    rw [shareW_eq, lin_csG]
  have h := S.outerSem_bits L g (List.range' 1 S.N) 0
  rw [← hys, bits_zero] at h
  rw [combW, membs, ← hL, h, zero_add, S.filter_range'_sort J hJ]
  congr 1
  rw [← List.sum_toFinset _ (Finset.sort_nodup J _), Finset.sort_toFinset]
  have hlag := lagrange_combine (pt S.basis) J (S.pt_injOn_J J hJ) α a
    (by rw [ha, List.length_map, length_chunks, hJt]; have := S.t_pos; omega)
  rw [← hlag]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.lprod_eq J hJ]

/-- **Privacy, on words**: for a `(t - 1)`-subset `J` and two secrets, XOR with a fixed word `d`
of `m` bits maps the coins of `α'` to coins of `α` with the same shares in `J`. -/
theorem exists_shift_word (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 S.N) (hJt : J.card = S.t - 1)
    (α α' : S.Fld) : ∃ d : List Bool, d.length = S.m ∧ ∀ u : List Bool, u.length = S.m →
      ∀ j ∈ J, S.shareW α u j = S.shareW α' (OTP.xorWord u d) j := by
  classical
  obtain ⟨δ, hδ, hδJ⟩ := exists_shift (pt S.basis) J (S.pt_injOn_J J hJ)
    (fun j hj => by
      have := hJ hj
      simp only [Finset.mem_Icc] at this
      exact pt_ne_zero S.basis (by omega) (by have := S.N_lt; omega))
    (α - α') (S.t - 1) hJt
  have hlen : ∀ v ∈ δ.map (bits S.basis), v.length = S.k := by
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨x, -, rfl⟩ := hv
    exact length_bits _ _
  refine ⟨(δ.map (bits S.basis)).flatten, ?_, fun u hu j hj => ?_⟩
  · rw [List.length_flatten, List.map_map]
    have : (δ.map ((List.length) ∘ bits S.basis)) = δ.map (fun _ => S.k) :=
      List.map_congr_left fun x _ => by simp
    rw [this, m, ← hδ]
    simp [mul_comm]
  · have hd : lin (csG S.basis (pt S.basis j : S.Fld) (S.t - 1) 1) (δ.map (bits S.basis)).flatten =
        α - α' := by
      rw [lin_csG, ← hδ, ← List.length_map (f := bits S.basis), chunks_flatten _ hlen,
        List.map_map]
      have : (δ.map (ofBits S.basis ∘ bits S.basis)) = δ := by
        conv_rhs => rw [← List.map_id δ]
        exact List.map_congr_left fun x _ => ofBits_bits _ x
      rw [this, hδJ j hj]
    have hl : u.length = ((δ.map (bits S.basis)).flatten).length := by
      rw [hu, List.length_flatten, List.map_map]
      have : (δ.map ((List.length) ∘ bits S.basis)) = δ.map (fun _ => S.k) :=
        List.map_congr_left fun x _ => by simp
      rw [this, m, ← hδ]
      simp [mul_comm]
    rw [shareW_eq, shareW_eq, lin_xorWord _ _ _ hl, hd]
    congr 1
    ring

/-! ### The cost -/

/-- The description length of a machine with `k` tapes and `S + 4` states (no oracle). -/
def descLenB (k S : ℕ) : ℕ := 6 * (S + 4) * 3 ^ k * 3 ^ 0 * Machine.entryBits k (S + 4) 0

theorem descLenB_mono (k : ℕ) {S S' : ℕ} (h : S ≤ S') : descLenB k S ≤ descLenB k S' := by
  unfold descLenB Machine.entryBits
  have := Nat.size_le_size (show S + 4 ≤ S' + 4 by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) le_rfl)
    le_rfl) (by omega)

/-- A bound on the states of the program of `G`: the parser (`790`) and the framer (`363`), at
most `60` per primitive of the loop-free part. -/
def sizeG : ℕ := 1153 + 60 * S.pcG1 + 60 * S.pcG2

/-- A bound on the states of the program of `C`: the parser (`1167`) and the framer (`363`), at
most `60` per primitive of the loop-free part. -/
def sizeC : ℕ := 1530 + 60 * S.pcC

/-- **The explicit cost bound**: the two clocks plus the two description lengths. -/
def Ncost : ℕ := S.clockG S.nG + S.clockC S.nC + (descLenB 8 S.sizeG + descLenB 10 S.sizeC)

theorem size_unfrP : Prog.unfrP.size = 377 := by decide
theorem size_frP : Prog.frP.size = 363 := by decide

theorem size_progG_le : S.progG.size ≤ S.sizeG := by
  have h1 := size_le_of_loopFree (lf_coinsLF (R := (2 : Fin 8)) (G := 7) S.m)
  have h2 := size_le_of_loopFree (lf_shareLoop (O := (0 : Fin 8)) (A := 1) (R := 2) (S := 5)
    (W := 6) (F := 7) (K := 3) (G := 3) S.k S.cstG (List.range' 1 S.N))
  rw [pcount_coinsLF] at h1
  rw [pcount_shareLoop S.k S.m S.cstG S.cstG_spec, List.length_range'] at h2
  simp only [progG, parseG, XProg.size_seq, XProg.size_frame, XProg.size_prog, size_unfrP,
    size_frP, sizeG, pcG1, pcG2]
  have : (Prog.prim (.clear (1 : Fin 8))).size = 36 := rfl
  rw [this]
  have e1 : S.coinsG.size = (coinsLF (2 : Fin 8) 7 S.m).size := rfl
  have e2 : S.coreG.size = (shareLoop (0 : Fin 8) 1 2 5 6 7 3 3 S.k S.cstG (List.range' 1 S.N)).size :=
    rfl
  rw [e1, e2]
  omega

theorem size_progC_le : S.progC.size ≤ S.sizeC := by
  have h1 := size_le_of_loopFree S.lf_coreC
  have h2 := S.pcount_coreC_le
  simp only [progC, parseC, XProg.size_seq, XProg.size_frame, XProg.size_prog, size_unfrP,
    size_frP, sizeC]
  have : (Prog.prim (.clear (1 : Fin 10))).size = 36 := rfl
  rw [this]
  omega

/-- **The cost of the implementation is at most `Ncost`.** -/
theorem cost_le : SecretSharing.cost S.impl ≤ S.Ncost := by
  have hne : SecretSharing.Alg.combine ≠ SecretSharing.Alg.share := by decide
  have eG : S.impl.machine SecretSharing.Alg.share = S.machineG := by simp [impl]
  have eC : S.impl.machine SecretSharing.Alg.combine = S.machineC := by simp [impl, hne]
  have cG := Kit.cost_machineC S.progG 0 0 (S.clockG S.nG)
  have cC := Kit.cost_machineC S.progC 0 0 (S.clockC S.nC)
  have tG : S.machineG.time = S.clockG S.nG := rfl
  have tC : S.machineC.time = S.clockC S.nC := rfl
  rw [Machine.cost] at cG cC
  rw [← machineG] at cG
  rw [← machineC] at cC
  have dG : S.machineG.descLen ≤ descLenB 8 S.sizeG := by
    have : S.machineG.descLen = descLenB 8 S.progG.size := by unfold descLenB; omega
    rw [this]; exact descLenB_mono 8 S.size_progG_le
  have dC : S.machineC.descLen ≤ descLenB 10 S.sizeC := by
    have : S.machineC.descLen = descLenB 10 S.progC.size := by unfold descLenB; omega
    rw [this]; exact descLenB_mono 10 S.size_progC_le
  rw [SecretSharing.cost, eG, eC, tG, tC, Ncost]
  omega

/-- **The submission**: no premises, cost bound `Ncost`. -/
noncomputable def submission (R : Registry) : Submission (SecretSharing S.space S.params) R where
  impl := S.impl
  deps _ := []
  N := S.Ncost

/-- Sanity: a setup exists (`GF(4)`, `2`-out-of-`3`), so the construction is not vacuous. -/
def example23 : Setup := ⟨2, 3, 2, by norm_num, by norm_num, by norm_num⟩

end Setup

end Shamir

end Foundations
