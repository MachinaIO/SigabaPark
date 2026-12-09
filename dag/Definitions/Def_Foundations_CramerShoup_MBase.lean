import Definitions.Def_Foundations_EtM_Machines
import Definitions.Def_Foundations_Impl_CramerShoup

/-!
# Explicit machines for Cramer–Shoup: shared definitions

Boneh–Shoup (v0.6), Section 12.5.3 (p. 488–489), the scheme `E_CS` with the laws
`CramerShoup.Laws` of `Def_Foundations_Impl_CramerShoup`. This file fixes what the machines of
`G`, `E` and `D` (files `Def_Foundations_CramerShoup_M*`) share:

* **Stages with a bigger arithmetic core.** The 42-tape stage `SchnorrM.machB t setup core post n`
  (bounded loader, `t` coins, loop-free `setup`, `NoGrow` arithmetic `core`, loop-free `post`) with
  the shape `ShapeX`, which allows a core of `tbC ≤ 40000` (Schnorr's `Shape` allows `8000`): the
  stages of `E_CS` run up to seven modular exponentiations in one core. `run_machBX` (the output
  law on every input), `deterministic_machBX` and `machCostX` (cost `≤ KMX · X^4` when the
  primitive counts and the input bound are at most `10^7 X`, the core has at most `10^6` states).
* **Words.** The parameter words `pwE, pwH, pwK, pwC`; exponents as `W`-bit words `ex a`
  (`W = width + 1`, as the registers of `ModArith`); the secret key
  `st R = (s, σ, τ, σ₁, τ₁, σ₂, τ₂)` (`α` is not needed to decrypt).
* **Group facts.** `inG_iff`: `v ∈ G` iff `|v| = width`, `val v < p` and `val v ^ q ≡ 1 (mod p)`
  (the `q`-th roots of unity of `Z_p` are the powers of the primitive `q`-th root `g`); `pow_elt`,
  `mul_elt`: exponent arithmetic of the encodings; `digestVal_eq`: `digestVal = val`.
* **The parse of a ciphertext** `par`: `ĉ = (v, w, z', c)` with `|v| = |w| = |z'| = width` and
  `|c| ≤ ctLen`, the components (`pv`, `pw'`, `pz`, `pc`, zero words otherwise), the membership flag
  `okP` and the word sizes `Sz`, `Nb`, `nn` bounding every word the stages handle.
* **The size** `X C t` of the statement of `Foundations.CramerShoup.machines_exist`.
-/

set_option linter.unusedSimpArgs false

namespace Foundations.CSM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.SchnorrM Foundations.DHM
open scoped ENNReal

/-! ### Stages with a bigger core -/

/-- The hypotheses on the pieces of a stage (Schnorr's `Shape` with a core of `tbC ≤ 40000`). -/
structure ShapeX (t : ℕ) (setup core post : Prog 42) (A B : ℕ) : Prop where
  lf_setup : setup.LoopFree
  cf_setup : setup.CoinFree
  wf_setup : setup.WF
  ng_core : core.NoGrow
  wf_core : core.WF
  tbC_core : tbC core ≤ 40000
  tbD_core : tbD core ≤ 4
  lf_post : post.LoopFree
  cf_post : post.CoinFree
  wf_post : post.WF
  pc_pre : 3 * t + 1 + pcount setup ≤ A
  pc_post : pcount post ≤ B

theorem timeBound_le_mprogX {t : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : ShapeX t setup core post A B) (n : ℕ) :
    timeBound (SchnorrM.mprog t setup core post) n ≤
        A * (2 * (n + A) + 5) + 40000 * (n + A + 1) ^ 4 + B * (2 * (n + A + B) + 5) ∧
      lenBound (SchnorrM.mprog t setup core post) n ≤ n + A + B := by
  have hlf : (coinsP 2 19 t ⨾ setup).LoopFree := ⟨lf_coinsP _ _ t, h.lf_setup⟩
  have hpc : pcount (coinsP (2 : Fin 42) 19 t ⨾ setup) ≤ A := by
    simp only [pcount, pcount_coinsP]; exact h.pc_pre
  have t1 := timeBound_le_pcount _ hlf n
  have l1 := lenBound_le_pcount _ hlf n
  set L1 := lenBound (coinsP (2 : Fin 42) 19 t ⨾ setup) n
  have t2 := timeBound_le core h.ng_core L1
  have l2 := lenBound_eq core h.ng_core L1
  have t3 := timeBound_le_pcount post h.lf_post L1
  have l3 := lenBound_le_pcount post h.lf_post L1
  have hL1 : L1 ≤ n + A := by omega
  have hpost := h.pc_post
  have e1 : timeBound (SchnorrM.mprog t setup core post) n =
      timeBound (coinsP 2 19 t ⨾ setup) n + (timeBound core L1 + timeBound post (lenBound core L1)) :=
    rfl
  have e2 : lenBound (SchnorrM.mprog t setup core post) n = lenBound post (lenBound core L1) := rfl
  rw [l2] at e1 e2
  refine ⟨?_, by omega⟩
  rw [e1]
  have a1 : pcount (coinsP (2 : Fin 42) 19 t ⨾ setup) *
      (2 * (n + pcount (coinsP (2 : Fin 42) 19 t ⨾ setup)) + 5) ≤ A * (2 * (n + A) + 5) :=
    Nat.mul_le_mul hpc (by omega)
  have a2 : tbC core * (L1 + 1) ^ tbD core ≤ 40000 * (n + A + 1) ^ 4 :=
    Nat.mul_le_mul h.tbC_core ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) h.tbD_core))
  have a3 : pcount post * (2 * (L1 + pcount post) + 5) ≤ B * (2 * (n + A + B) + 5) :=
    Nat.mul_le_mul hpost (by omega)
  omega

/-- **The output law of a stage, on every input**: the bounded loader keeps the first `n + 1`
input bits, the `t` coins `u` are drawn onto tape `2`, then the program is deterministic. -/
theorem run_machBX {t : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : ShapeX t setup core post A B) (n : ℕ) (x : List Bool) :
    (machB t setup core post n).run x = (BitString.uniformList t).map fun u =>
      run post (run core (run setup (Function.update (inputStore 0 (x.take (n + 1))) 2 u))) 1 := by
  have hwf : (XProg.prog (SchnorrM.mprog t setup core post)).WF :=
    ⟨⟨wf_coinsP _ _ t, h.wf_setup⟩, h.wf_core, h.wf_post⟩
  rw [machB, XProg.run_toMachineB _ hwf]
  change (Prog.law (SchnorrM.mprog t setup core post) (inputStore 0 (x.take (n + 1)))).map _ = _
  have hcp : (core ⨾ post).CoinFree := by
    have := coinFree_of_noGrow h.ng_core
    have := h.cf_post
    simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨by assumption, by assumption⟩
  rw [SchnorrM.mprog, Prog.law_seq, Prog.law_seq, law_coinsP (by decide) t _ (by simp [inputStore]),
    PMF.bind_map]
  simp only [Function.comp_def, Prog.law_eq_run_of_coinFree _ h.cf_setup, PMF.pure_bind,
    Prog.law_eq_run_of_coinFree _ hcp, PMF.map_bind]
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  congr 1

/-- A coin-free stage: the output law is the point mass at the run of the program. -/
theorem run_machBX_zero {setup core post : Prog 42} {A B : ℕ} (h : ShapeX 0 setup core post A B)
    (n : ℕ) (x : List Bool) :
    (machB 0 setup core post n).run x =
      PMF.pure (run post (run core (run setup (Function.update (inputStore 0 (x.take (n + 1))) 2
        []))) 1) := by
  rw [run_machBX h n x, BitString.uniformList_zero, PMF.pure_map]

/-- The input of a stage at most `n` bits long is loaded entirely. -/
theorem run_machBX_zero_of_le {setup core post : Prog 42} {A B : ℕ}
    (h : ShapeX 0 setup core post A B) (n : ℕ) (x : List Bool) (hx : x.length ≤ n) :
    (machB 0 setup core post n).run x =
      PMF.pure (run post (run core (run setup (Function.update (inputStore 0 x) 2 []))) 1) := by
  rw [run_machBX_zero h n x, List.take_of_length_le (by omega)]

/-- The closed-form clock of a stage with a big core. -/
def clockBX (n A B : ℕ) : ℕ :=
  (2 * (n + 1) + 2) + (A * (2 * (n + 1 + A) + 5) + 40000 * (n + 1 + A + 1) ^ 4 +
    B * (2 * (n + 1 + A + B) + 5)) + (2 * (n + 1 + A + B) + 2)

theorem time_machBX_le {t : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : ShapeX t setup core post A B) (n : ℕ) :
    (machB t setup core post n).time ≤ clockBX n A B := by
  rw [machB, XProg.time_toMachineB, XProg.totalTimeB]
  have hb : ∀ i, Prog.inputBound (0 : Fin 42) (n + 1) i ≤ n + 1 := by
    intro i
    simp only [Prog.inputBound, Function.update_apply]
    split_ifs <;> omega
  obtain ⟨h1, h2⟩ := Kit.xubp_prog (ubp_global (SchnorrM.mprog t setup core post) (n + 1)) _ hb
  have h3 := h2 1
  obtain ⟨h4, h5⟩ := timeBound_le_mprogX h (n + 1)
  unfold clockBX
  omega

theorem clockBX_le {n A B Y : ℕ} (h : n + A + B + 2 ≤ Y) : clockBX n A B ≤ 40018 * Y ^ 4 := by
  have hY : 1 ≤ Y := by omega
  have a1 : A * (2 * (n + 1 + A) + 5) ≤ Y * (7 * Y) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : (n + 1 + A + 1) ^ 4 ≤ Y ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have a3 : B * (2 * (n + 1 + A + B) + 5) ≤ Y * (7 * Y) := Nat.mul_le_mul (by omega) (by omega)
  have b1 : Y ≤ Y ^ 4 := Nat.le_self_pow (by norm_num) Y
  have b2 : Y * Y ≤ Y ^ 4 := by
    rw [show Y ^ 4 = (Y * Y) * (Y * Y) by ring]; exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold clockBX
  have : Y * (7 * Y) = 7 * (Y * Y) := by ring
  omega

theorem size_mprog_leX {t : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : ShapeX t setup core post A B) :
    (SchnorrM.mprog t setup core post).size ≤ 60 * A + 60 * B + core.size := by
  have h1 := size_le_of_loopFree (p := coinsP (2 : Fin 42) 19 t ⨾ setup) ⟨lf_coinsP _ _ t, h.lf_setup⟩
  have h2 := size_le_of_loopFree h.lf_post
  have h3 : pcount (coinsP (2 : Fin 42) 19 t ⨾ setup) ≤ A := by
    simp only [pcount, pcount_coinsP]; exact h.pc_pre
  have h4 := h.pc_post
  have e : (SchnorrM.mprog t setup core post).size =
      (coinsP (2 : Fin 42) 19 t ⨾ setup).size + (core.size + post.size) := rfl
  rw [e]
  omega

/-- Coin-free pieces give a deterministic stage. -/
theorem deterministic_machBX {setup core post : Prog 42} {A B : ℕ}
    (h : ShapeX 0 setup core post A B) (n : ℕ) : (machB 0 setup core post n).Deterministic := by
  refine XProg.deterministic_toMachineB _ ?_ 0 1 n
  have h1 := h.cf_setup
  have h2 := coinFree_of_noGrow h.ng_core
  have h3 := h.cf_post
  simp only [XProg.CoinFree, XProg.coinFreeB, Prog.CoinFree, SchnorrM.mprog, Prog.coinFreeB, coinsP,
    Bool.and_eq_true, Bool.true_and] at *
  exact ⟨h1, h2, h3⟩

/-- A shape of Schnorr's kind is a shape with a big core. -/
theorem Shape.toX {t : ℕ} {setup core post : Prog 42} {A B : ℕ} (h : Shape t setup core post A B) :
    ShapeX t setup core post A B where
  lf_setup := h.lf_setup
  cf_setup := h.cf_setup
  wf_setup := h.wf_setup
  ng_core := h.ng_core
  wf_core := h.wf_core
  tbC_core := h.tbC_core.trans (by norm_num)
  tbD_core := h.tbD_core
  lf_post := h.lf_post
  cf_post := h.cf_post
  wf_post := h.wf_post
  pc_pre := h.pc_pre
  pc_post := h.pc_post

theorem mach_cost_leX {t' : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : ShapeX t' setup core post A B) (hcs : core.size ≤ 1000000) (n Y Z : ℕ)
    (hY : n + A + B + 2 ≤ Y) (hZ : 60 * A + 60 * B + 1000000 + n + 5 ≤ Z) :
    (machB t' setup core post n).time + (machB t' setup core post n).descLen ≤
      40018 * Y ^ 4 + 1038 * 3 ^ 42 * Z ^ 2 := by
  have h1 := (time_machBX_le h n).trans (clockBX_le hY)
  have h2 := size_mprog_leX h
  rw [descLen_machB]
  have h3 := descLen_le (S := (SchnorrM.mprog t' setup core post).size + (n + 3) + 2) (Z := Z)
    (by omega)
  omega

/-- The constant of a stage. -/
def KMX : ℕ := 40018 * 40000000 ^ 4 + 1038 * 3 ^ 42 * 2000000000 ^ 2

/-- **A stage costs at most `KMX · X^4`** when its primitive counts and input bound are at most
`10^7 X` and its core has at most `10^6` states. -/
theorem machCostX {t' : ℕ} {setup core post : Prog 42} {A B : ℕ}
    (h : ShapeX t' setup core post A B) (hcs : core.size ≤ 1000000) (n X : ℕ) (hX : 1 ≤ X)
    (hA : A ≤ 10000000 * X) (hB : B ≤ 10000000 * X) (hn : n ≤ 10000000 * X) :
    (machB t' setup core post n).cost ≤ KMX * X ^ 4 := by
  have c := mach_cost_leX h hcs n (40000000 * X) (2000000000 * X) (by omega) (by omega)
  have p1 : (40000000 * X) ^ 4 = 40000000 ^ 4 * X ^ 4 := by ring
  have p2 : (2000000000 * X) ^ 2 ≤ 2000000000 ^ 2 * X ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q2 : 1038 * 3 ^ 42 * (2000000000 * X) ^ 2 ≤ 1038 * 3 ^ 42 * (2000000000 ^ 2 * X ^ 4) :=
    Nat.mul_le_mul_left _ p2
  rw [p1] at c
  unfold KMX Machine.cost
  nlinarith

/-! ### Words -/

section Words

variable (C : CramerShoup.Comp)

/-- The parameters word of the scheme. -/
def pwE : List Bool := PKE.paramsWord C.p
/-- The parameters word of `H'`. -/
def pwH : List Bool := TCRHash.paramsWord C.pH
/-- The parameters word of the KDF `H`. -/
def pwK : List Bool := KDF.paramsWord C.pK
/-- The parameters word of the cipher `E_s`. -/
def pwC : List Bool := Cipher.paramsWord C.pC

/-- The width of the registers, `width + 1`. -/
abbrev W : ℕ := DHImpl.W C.P

/-- An exponent as a register word. -/
def ex (a : ℕ) : List Bool := toBits (W C) a

/-- **The secret key** `(s, σ, τ, σ₁, τ₁, σ₂, τ₂)`, exponents as register words. -/
def st (R : CramerShoup.Rest) : List Bool :=
  encodeTuple [R.s, ex C R.σ, ex C R.τ, ex C R.σ₁, ex C R.τ₁, ex C R.σ₂, ex C R.τ₂]

/-- The word of `width` zero bits (the default group word). -/
def zw : List Bool := List.replicate C.P.width false

/-- **The parse of a ciphertext**: `ĉ = (v, w, z', c)` with `|v| = |w| = |z'| = width` and
`|c| ≤ ctLen`. -/
noncomputable def par (ĉ : List Bool) : Option (List Bool × List Bool × List Bool × List Bool) :=
  match decodeArgs 4 ĉ with
  | some [v, w, z', c] =>
    if v.length = C.P.width ∧ w.length = C.P.width ∧ z'.length = C.P.width ∧ c.length ≤ C.ctLen
    then some (v, w, z', c) else none
  | _ => none

/-- The parsed components, zero words if the parse fails. -/
noncomputable def parD (ĉ : List Bool) : List Bool × List Bool × List Bool × List Bool :=
  (par C ĉ).getD (zw C, zw C, zw C, [])

/-- `v` of the parse. -/
noncomputable def pv (ĉ : List Bool) : List Bool := (parD C ĉ).1
/-- `w` of the parse. -/
noncomputable def pw' (ĉ : List Bool) : List Bool := (parD C ĉ).2.1
/-- `z'` of the parse. -/
noncomputable def pz (ĉ : List Bool) : List Bool := (parD C ĉ).2.2.1
/-- `c` of the parse. -/
noncomputable def pc (ĉ : List Bool) : List Bool := (parD C ĉ).2.2.2

/-- **The flag of the first stage of `D`**: the parse succeeded and `v, w` pass the membership
test `val < p`, `(val mod p)^q ≡ 1`. -/
noncomputable def okP (ĉ : List Bool) : Bool :=
  (par C ĉ).isSome && decide (val (pv C ĉ) < C.P.p) && decide (val (pw' C ĉ) < C.P.p) &&
    decide ((val (pv C ĉ) % C.P.p) ^ C.P.q % C.P.p = 1) &&
    decide ((val (pw' C ĉ) % C.P.p) ^ C.P.q % C.P.p = 1)

/-- `v` reduced mod `p`, as a group word. -/
noncomputable def vr (ĉ : List Bool) : List Bool := toBits C.P.width (val (pv C ĉ) % C.P.p)
/-- `w` reduced mod `p`, as a group word. -/
noncomputable def wr (ĉ : List Bool) : List Bool := toBits C.P.width (val (pw' C ĉ) % C.P.p)

/-- `f(v, w) = v^σ w^τ` as computed by the first stage of `D` (two modular exponentiations). -/
noncomputable def zP (R : CramerShoup.Rest) (ĉ : List Bool) : ℕ :=
  ((val (pv C ĉ) % C.P.p) ^ R.σ % C.P.p) * (val (pw' C ĉ) % C.P.p) ^ R.τ % C.P.p

/-- `f'(v, w, ρ) = v^{σ₁+ρσ₂} w^{τ₁+ρτ₂}` as computed by the second stage of `D`, on group words
`a, b` and the exponents. -/
def yQ (a b : List Bool) (ρ s1 t1 s2 t2 : ℕ) : ℕ :=
  ((val a) ^ ((s1 + ρ * s2) % C.P.q) % C.P.p) * (val b) ^ ((t1 + ρ * t2) % C.P.q) % C.P.p

/-- A flag as a word: `[1]` or the empty word (EtM's `flagW`). -/
abbrev flagW (b : Bool) : List Bool := EtMM.flagW b

/-- The output of the first stage of `D` on `(st R, ĉ)`: the input of `H'`
`(pwH, s, (v, w))`, then the flag, `v, w, z', c`, `f(v, w)` and `σ₁, τ₁, σ₂, τ₂`. -/
noncomputable def outP (R : CramerShoup.Rest) (ĉ : List Bool) : List Bool :=
  MultiTapeTM.frame (encodeTuple [pwH C, R.s, encodeTuple [vr C ĉ, wr C ĉ]]) ++
    encodeTuple [flagW (okP C ĉ), vr C ĉ, wr C ĉ, pz C ĉ, pc C ĉ,
      toBits C.P.width (zP C R ĉ), ex C R.σ₁, ex C R.τ₁, ex C R.σ₂, ex C R.τ₂]

/-- The output of the first stage of `E` on `(pk α R, m)` with the randomness `β`: the input of
`H'` `(pwH, s, (v, w))`, then `β`, `h, h₁, h₂`, `v, w` and `m`. -/
def outA (α : ℕ) (R : CramerShoup.Rest) (β : ℕ) (m : List Bool) : List Bool :=
  encodeTuple [encodeTuple [pwH C, R.s, encodeTuple [C.P.elt β, C.P.elt (α * β % C.P.q)]],
    ex C β, C.P.elt (CramerShoup.hE C α R), C.P.elt (CramerShoup.h1E C α R),
    C.P.elt (CramerShoup.h2E C α R), C.P.elt β, C.P.elt (α * β % C.P.q), m]

/-- The second output variable of a machine output word, as `out2` reads it. -/
noncomputable def dec2 (w : List Bool) : List Bool × List Bool :=
  ((decodeTuple 2 w).getD 0 [], (decodeTuple 2 w).getD 1 [])

/-! #### Sizes -/

/-- The worst-case steps of `H'`. -/
abbrev Th : ℕ := (C.hH.machine TCRHash.Alg.hash).time
/-- The worst-case steps of `H`. -/
abbrev Tk : ℕ := (C.h.machine KDF.Alg.eval).time
/-- The worst-case steps of `E_s`. -/
abbrev Te : ℕ := (C.e.machine AE.Alg.enc).time
/-- The worst-case steps of `D_s`. -/
abbrev Td : ℕ := (C.e.machine AE.Alg.dec).time

/-- The sum of the sizes every word of the stages is bounded by. -/
def Sz : ℕ :=
  (pwE C).length + (pwH C).length + (pwK C).length + (pwC C).length +
    (encFinset C.p.msgLens).length + C.pH.keyLen + C.ctLen + C.P.width + Th C + Tk C + Te C +
    Td C + 1

/-- The bound on the variable-length words the stages handle. -/
def Nb : ℕ := 64 * Sz C

/-- The bound on the inputs of the stages. -/
def nn : ℕ := 64 * Nb C

/-- **The size of the statement** of `Foundations.CramerShoup.machines_exist`. -/
def X (t : ℕ) : ℕ :=
  C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
    C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
    (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
    AE.cost C.e + 1

theorem one_le_X (t : ℕ) : 1 ≤ X C t := by unfold X; omega

theorem len_pwE : (pwE C).length = 2 * C.p.secBits + 2 * (encFinset C.p.msgLens).length + 2 := by
  rw [pwE, PKE.paramsWord, ElGamalM.ElG.len_tuple2]; simp [unary]

theorem Sz_le (t : ℕ) : Sz C ≤ 8 * X C t := by
  have h1 := len_pwE C
  have hH : Th C ≤ TCRHash.cost C.hH := by simp only [Th, TCRHash.cost]; omega
  have hK : Tk C ≤ KDF.cost C.h := by simp only [Tk, KDF.cost]; omega
  have hE : Te C + Td C ≤ AE.cost C.e := by simp only [Te, Td, AE.cost]; omega
  simp only [Sz, X, pwH, pwK, pwC] at *
  omega

theorem Nb_le (t : ℕ) : Nb C ≤ 512 * X C t := by
  have := Sz_le C t; unfold Nb; omega

theorem nn_le (t : ℕ) : nn C ≤ 32768 * X C t := by
  have := Nb_le C t; unfold nn; omega

theorem width_le_Sz : C.P.width + 1 ≤ Sz C := by unfold Sz; omega

theorem t_le_X (t : ℕ) : t ≤ X C t := by unfold X; omega

end Words

/-! ### Group facts -/

section Group

variable {C : CramerShoup.Comp}

theorem digestVal_eq : ∀ d : List Bool, CramerShoup.digestVal d = val d
  | [] => rfl
  | b :: d => by
    rw [CramerShoup.digestVal, digestVal_eq d]
    cases b <;> simp [val] <;> ring

theorem p_pos (hv : C.P.Valid) : 0 < C.P.p := by have := (DHImpl.valid_facts hv).1; omega

theorem elt_eq_toBits (α : ℕ) : C.P.elt α = toBits C.P.width (C.P.g ^ α % C.P.p) :=
  DHImpl.elt_eq α

theorem val_elt (hv : C.P.Valid) (α : ℕ) : val (C.P.elt α) = C.P.g ^ α % C.P.p :=
  ElGamalM.ElG.val_elt hv α

theorem length_elt (α : ℕ) : (C.P.elt α).length = C.P.width := ElGamalM.ElG.length_elt α

/-- `(g^a)^e = g^{a e mod q}`. -/
theorem pow_elt (hv : C.P.Valid) (a e : ℕ) :
    (C.P.g ^ a % C.P.p) ^ e % C.P.p = C.P.g ^ (a * e % C.P.q) % C.P.p :=
  DHM.dh_key hv.2.2.2.1 a e

/-- `g^a g^b = g^{(a + b) mod q}`. -/
theorem mul_elt (hv : C.P.Valid) (a b : ℕ) :
    (C.P.g ^ a % C.P.p) * (C.P.g ^ b % C.P.p) % C.P.p = C.P.g ^ ((a + b) % C.P.q) % C.P.p := by
  rw [← Nat.mul_mod, ← pow_add]
  have h1 := pow_elt hv 1 (a + b)
  rw [pow_one, one_mul, ← Nat.pow_mod] at h1
  exact h1

/-- `g^a mod p` depends only on `a mod q`. -/
theorem g_pow_mod_q (hv : C.P.Valid) (a : ℕ) :
    C.P.g ^ (a % C.P.q) % C.P.p = C.P.g ^ a % C.P.p := by
  have h1 := pow_elt hv 1 a
  rw [pow_one, one_mul, ← Nat.pow_mod] at h1
  exact h1.symm

/-- `elt a` depends only on `a mod q`. -/
theorem elt_mod_q (hv : C.P.Valid) (a : ℕ) : C.P.elt (a % C.P.q) = C.P.elt a := by
  rw [elt_eq_toBits, elt_eq_toBits, g_pow_mod_q hv]

/-- **Membership in `G`**: `v ∈ G` iff `|v| = width`, `val v < p` and `val v ^ q ≡ 1 (mod p)`. -/
theorem inG_iff (hv : C.P.Valid) (v : List Bool) :
    CramerShoup.InG C v ↔ v.length = C.P.width ∧ val v < C.P.p ∧ val v ^ C.P.q % C.P.p = 1 := by
  have hf := DHImpl.valid_facts hv
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨length_elt a, by rw [val_elt hv]; exact Nat.mod_lt _ (by omega), ?_⟩
    rw [val_elt hv, pow_elt hv, Nat.mul_mod_left, pow_zero, Nat.one_mod_eq_one.mpr (by omega)]
  · rintro ⟨hl, hlt, hq⟩
    haveI := Schnorr.fact_p hv
    have hprim : IsPrimitiveRoot (Schnorr.gen C.P) C.P.q := by
      have := IsPrimitiveRoot.orderOf (Schnorr.gen C.P)
      rwa [Schnorr.orderOf_gen hv] at this
    haveI : NeZero C.P.q := ⟨hv.2.1.ne_zero⟩
    have hξ : ((val v : ℕ) : ZMod C.P.p) ^ C.P.q = 1 := by
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, hq, Nat.cast_one]
    obtain ⟨i, hi, hgi⟩ := hprim.eq_pow_of_pow_eq_one hξ
    refine ⟨i, hi, ?_⟩
    have hval : (Schnorr.gen C.P ^ i).val = val v := by
      rw [hgi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [elt_eq_toBits, ← SchnorrM.SchnorrImpl.val_gen_pow, hval, ← hl, toBits_val]

/-- The exponent of a group word. -/
theorem elt_dlogOf (hv : C.P.Valid) {v : List Bool} (h : CramerShoup.InG C v) :
    C.P.elt (CramerShoup.dlogOf C v) = v ∧ CramerShoup.dlogOf C v < C.P.q := by
  unfold CramerShoup.dlogOf
  split_ifs with h'
  · exact ⟨(Nat.find_spec h').2, (Nat.find_spec h').1⟩
  · exact absurd h h'

theorem val_toBits_lt {W x : ℕ} (h : x < 2 ^ W) : val (toBits W x) = x := ModArith.toBits_lt_val h

theorem toBits_width_inj (hv : C.P.Valid) {x y : ℕ} (hx : x < C.P.p) (hy : y < C.P.p) :
    toBits C.P.width x = toBits C.P.width y ↔ x = y := by
  have h := (DHImpl.valid_facts hv).2.2.2
  exact SchnorrM.SchnorrImpl.toBits_inj (by omega) (by omega)

end Group

end Foundations.CSM
