import Definitions.Def_Foundations_ElGamal_Reduction
import Definitions.Def_Foundations_StreamCipher_Post

/-!
# Theorem 11.5 (ElGamal): the reduction hypothesis from the kits

Boneh–Shoup (v0.6), Section 11.5.2 (p. 448–451), proof of Theorem 11.5. The wrappers `B_ddh,b`,
`B_kdf,b` and `B_s` of an ElGamal adversary `A` are built in `Def_Foundations_ElGamal_Reduction`
(`machDDH`, `machKDF`, `machSS`) from kits, where their laws are proved. This file proves their
**costs** and assembles **`ElGamal.Reductions`** (`Def_Foundations_Impl_ElGamal`) with a cost factor
`C · X^d`, `X = ElGamal.sizeX`, from kits whose constants do not depend on the parameters.

## Main results

* `cost_inl_le`, `cost_red_le`: the closed part `red` of the DDH and KDF wrappers costs at most
  `redF · cost A` (the core's per-query inlining bound `Machine.cost_inlineOracleInitP_le`, the
  fetch kit's factor `cF (NA + 1)`, and the composition with the post-processor as in
  `StreamCipher.cost_red_le`);
* `cost_machDDH_le`, `cost_machKDF_le`: `≤ 500000 · cost(Pre) · redF · cost A`
  (`Machine.cost_andThenLin_le_mul`);
* `cost_machSS_le`: `≤ fwdFactor0 · wsFactor 0 · cF (NA + 1) · cost A`
  (`InlineFwd.cost_fwdMachine_le`);
* polynomial bounds: with `U = KC · X^DU` (`KC` the sum of the kits' constants plus one,
  `DU` the sum of their exponents plus one), every factor is at most a numeric constant times
  `U^7` (`ddhFactor_le`, `ssFactor_le`);
* **`reductions_of_kits`**: from a fetch kit, the stream-cipher post-processor kit and, for every
  valid group, the four parameter-dependent kits with fixed constants, there are `C, d` with
  `ElGamal.Reductions … (expSampler q t) (C X^d) (C X^d) (C X^d)` for all parameters.

The existence of the kits is stated as separate theorem nodes
(`Foundations.ElGamalR.fetchKit_exists`, `encHandlerKit_exists`, `fwdHandlerKit_exists`,
`preDDHKit_exists`, `preKDFKit_exists`).
-/

set_option linter.unusedSectionVars false

namespace Foundations.ElGamalR

open SigabaNeo SigabaNeo.Inline Cslib Foundations.ElGamal Foundations.DLog

/-! ### Costs of the wrappers -/

section Costs

variable {P : ZpParams} {p : PKE.Params} {secK secS zLen t : ℕ} {h : Impl KDF.sig}
  {e : Impl Cipher.sig} {cF cE dE cP dP cW dW : ℕ}

/-- The factor of the inlined machine. -/
def inlF (K : EncHandlerKit P p secK secS zLen t h e cE dE) (cF : ℕ) (b : Bool) : ℕ :=
  initFactorP (K.H b) K.q₀ K.q₁ (LB P p e) 0 (EB P p zLen h) * (cF * (NA P p + 1))

theorem cost_inl_le (FK : FetchKit cF) (K : EncHandlerKit P p secK secS zLen t h e cE dE)
    (b : Bool) (A : Machine 1) : (inl FK K b A).cost ≤ inlF K cF b * A.cost := by
  have h1 := Machine.cost_inlineOracleInitP_le (FK.F (NA P p) A) (K.H b) [] (EB P p zLen h)
    K.q₀ K.q₁ (LB P p e)
  have h2 := FK.cost_le (NA P p) A
  unfold inl inlF
  calc _ ≤ initFactorP (K.H b) K.q₀ K.q₁ (LB P p e) [].length (EB P p zLen h) *
        (FK.F (NA P p) A).cost := h1
    _ ≤ initFactorP (K.H b) K.q₀ K.q₁ (LB P p e) 0 (EB P p zLen h) *
        (cF * (NA P p + 1) * A.cost) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- The factor of the closed part of the DDH and KDF wrappers. -/
def redF (K : EncHandlerKit P p secK secS zLen t h e cE dE) (cF : ℕ)
    (Post : StreamCipher.PostKit) (b : Bool) : ℕ :=
  498960 * Post.D * inlF K cF b + 11 * inlF K cF b + Post.c₁ +
    (10 + Post.c₀ + Post.c₁ * (2 + 2 * EB P p zLen h))

theorem cost_red_le (FK : FetchKit cF) (K : EncHandlerKit P p secK secS zLen t h e cE dE)
    (Post : StreamCipher.PostKit) (b : Bool) (A : Machine 1) :
    (red FK K Post b A).cost ≤ redF K cF Post b * A.cost := by
  set I := inl FK K b A with hI
  have hIc : I.cost ≤ inlF K cF b * A.cost := cost_inl_le FK K b A
  have hIt : I.time ≤ I.cost := Machine.time_le_cost I
  have ht := Machine.time_andThenLin_le I (Post.M (postN P p zLen h A))
  have hd := Machine.descLen_andThenLin_le I (Post.M (postN P p zLen h A))
  have hPt := Post.time_le (postN P p zLen h A)
  have hPd := Post.descLen_le (postN P p zLen h A)
  have hA1 : 1 ≤ A.cost := Machine.one_le_cost A
  have hAt : A.time ≤ A.cost := by unfold Machine.cost; omega
  have hd' : (I.andThenLin (Post.M (postN P p zLen h A))).descLen ≤
      498960 * Post.D * inlF K cF b * A.cost := by
    calc _ ≤ 498960 * I.cost * (Post.M (postN P p zLen h A)).descLen := hd
      _ ≤ 498960 * (inlF K cF b * A.cost) * Post.D := by gcongr
      _ = _ := by ring
  have hPt' : (Post.M (postN P p zLen h A)).time ≤
      Post.c₁ * A.cost + Post.c₀ + Post.c₁ * (2 + 2 * EB P p zLen h) := by
    have hPt2 : (Post.M (postN P p zLen h A)).time ≤
        Post.c₁ * (A.time + 2 + 2 * EB P p zLen h) + Post.c₀ := hPt
    have : Post.c₁ * (A.time + 2 + 2 * EB P p zLen h) ≤
        Post.c₁ * A.cost + Post.c₁ * (2 + 2 * EB P p zLen h) := by
      rw [show A.time + 2 + 2 * EB P p zLen h = A.time + (2 + 2 * EB P p zLen h) by ring,
        mul_add]
      gcongr
    omega
  have hc : (10 + Post.c₀ + Post.c₁ * (2 + 2 * EB P p zLen h)) ≤
      (10 + Post.c₀ + Post.c₁ * (2 + 2 * EB P p zLen h)) * A.cost :=
    Nat.le_mul_of_pos_right _ hA1
  have hcost : (red FK K Post b A).cost =
      (I.andThenLin (Post.M (postN P p zLen h A))).time +
        (I.andThenLin (Post.M (postN P p zLen h A))).descLen := rfl
  have hIt' : 11 * I.time ≤ 11 * inlF K cF b * A.cost := by
    have := hIt.trans hIc
    calc 11 * I.time ≤ 11 * (inlF K cF b * A.cost) := by omega
      _ = _ := by ring
  rw [hcost]
  have e : redF K cF Post b * A.cost = 498960 * Post.D * inlF K cF b * A.cost +
      11 * inlF K cF b * A.cost + Post.c₁ * A.cost +
      (10 + Post.c₀ + Post.c₁ * (2 + 2 * EB P p zLen h)) * A.cost := by
    unfold redF; ring
  rw [e]
  omega

theorem cost_machDDH_le (Pre : PreDDHKit P p secK secS zLen t h e cP dP) (FK : FetchKit cF)
    (K : EncHandlerKit P p secK secS zLen t h e cE dE) (Post : StreamCipher.PostKit) (b : Bool)
    (A : Machine 1) :
    (machDDH Pre FK K Post b A).cost ≤ 500000 * Pre.M.cost * redF K cF Post b * A.cost := by
  have h1 := Machine.cost_andThenLin_le_mul Pre.M (red FK K Post b A)
  have h2 := cost_red_le FK K Post b A
  unfold machDDH
  calc _ ≤ 500000 * Pre.M.cost * (red FK K Post b A).cost := h1
    _ ≤ 500000 * Pre.M.cost * (redF K cF Post b * A.cost) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

theorem cost_machKDF_le (Pre : PreKDFKit P p secK secS zLen t h e cP dP) (FK : FetchKit cF)
    (K : EncHandlerKit P p secK secS zLen t h e cE dE) (Post : StreamCipher.PostKit) (b : Bool)
    (A : Machine 1) :
    (machKDF Pre FK K Post b A).cost ≤ 500000 * Pre.M.cost * redF K cF Post b * A.cost := by
  have h1 := Machine.cost_andThenLin_le_mul Pre.M (red FK K Post b A)
  have h2 := cost_red_le FK K Post b A
  unfold machKDF
  calc _ ≤ 500000 * Pre.M.cost * (red FK K Post b A).cost := h1
    _ ≤ 500000 * Pre.M.cost * (redF K cF Post b * A.cost) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- The factor of the cipher adversary. -/
noncomputable def ssF (KF : FwdHandlerKit P p secK secS zLen t h e cW dW) (cF : ℕ) : ℕ :=
  InlineFwd.fwdFactor0 KF.Hf (cW * sizeX P p secK secS zLen t h e ^ dW) (LB P p e) 0 *
    InlineFwd.wsFactor 0 * (cF * (NA P p + 1))

theorem cost_machSS_le (FK : FetchKit cF) (KF : FwdHandlerKit P p secK secS zLen t h e cW dW)
    (A : Machine 1) : (machSS FK KF A).cost ≤ ssF KF cF * A.cost := by
  have h1 := InlineFwd.cost_fwdMachine_le KF.Hf (FK.F (NA P p) A) []
    (cW * sizeX P p secK secS zLen t h e ^ dW) (LB P p e)
  have h2 := FK.cost_le (NA P p) A
  unfold machSS ssF
  calc _ ≤ (InlineFwd.fwdFactor0 KF.Hf (cW * sizeX P p secK secS zLen t h e ^ dW) (LB P p e)
        [].length * InlineFwd.wsFactor [].length) * (FK.F (NA P p) A).cost := h1
    _ ≤ (InlineFwd.fwdFactor0 KF.Hf (cW * sizeX P p secK secS zLen t h e ^ dW) (LB P p e) 0 *
        InlineFwd.wsFactor 0) * (cF * (NA P p + 1) * A.cost) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

end Costs

/-! ### Polynomial bounds -/

section Poly

variable {P : ZpParams} {p : PKE.Params} {secK secS zLen t : ℕ} {h : Impl KDF.sig}
  {e : Impl Cipher.sig}

theorem NA_le : NA P p ≤ 8 * sizeX P p secK secS zLen t h e := by
  have : NA P p = 4 * p.secBits + 4 * (encFinset p.msgLens).length + 2 * P.width + 6 := by
    simp [NA, PKE.view, PKE.paramsWord, length_encodeTuple, length_elt, unary]; ring
  rw [this]; unfold sizeX; omega

theorem TK_le : TK h ≤ sizeX P p secK secS zLen t h e := by
  unfold TK sizeX KDF.cost; omega

theorem TE_le : TE e ≤ sizeX P p secK secS zLen t h e := by
  unfold TE sizeX Cipher.cost; omega

theorem EB_le : EB P p zLen h ≤ 25 * sizeX P p secK secS zLen t h e := by
  have h1 := NA_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)
  have h2 := TK_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)
  unfold EB NK; unfold sizeX at h1 h2 ⊢; omega

theorem LB_le : LB P p e ≤ 14 * sizeX P p secK secS zLen t h e := by
  have h1 := NA_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)
  have h2 := TE_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)
  unfold LB; unfold sizeX at h1 h2 ⊢; omega

/-- The numeric constant of the description factor of two-channel routines. -/
def LDc : ℕ := 360 * 3 ^ 6 * 27 * 65

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

/-- **The description factor of two routines** with `3^m ≤ U` and at most `U + 1` states each is
at most `LDc · U^3`. -/
theorem linDescFactor_le {m : ℕ} (H : Fin 2 → Routine (m + 3)) (U : ℕ) (hU : 1 ≤ U)
    (hm : 3 ^ m ≤ U) (hs : ∀ o, (H o).states ≤ U + 1) : linDescFactor H ≤ LDc * U ^ 3 := by
  have hm' : m ≤ U := (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans hm
  set Z := 1 + ∑ o, (9 + (H o).states) with hZ
  have hZle : Z ≤ 23 * U := by
    rw [hZ, Fin.sum_univ_two]; have := hs 0; have := hs 1; omega
  have hsz := size_le_self Z
  have e : linDescFactor H =
      360 * 3 ^ (2 * 2 + 2 + m) * (Z + 4) * (4 * (2 * 2 + 2 + m) + 14 + Nat.size Z) := rfl
  rw [e]
  have h3 : 3 ^ (2 * 2 + 2 + m) ≤ 3 ^ 6 * U := by
    rw [show 2 * 2 + 2 + m = 6 + m by ring, pow_add]; exact Nat.mul_le_mul_left _ hm
  have h4 : Z + 4 ≤ 27 * U := by omega
  have h5 : 4 * (2 * 2 + 2 + m) + 14 + Nat.size Z ≤ 65 * U := by omega
  calc 360 * 3 ^ (2 * 2 + 2 + m) * (Z + 4) * (4 * (2 * 2 + 2 + m) + 14 + Nat.size Z)
      ≤ 360 * (3 ^ 6 * U) * (27 * U) * (65 * U) := by gcongr
    _ = LDc * U ^ 3 := by unfold LDc; ring

/-- The constants of the kits, summed. -/
def KC (cF cE dE cW dW cP dP cQ dQ : ℕ) (Post : StreamCipher.PostKit) : ℕ :=
  cF + cE + cW + cP + cQ + Post.D + Post.c₀ + Post.c₁ + 1

/-- The exponents of the kits, summed. -/
def DU (dE dW dP dQ : ℕ) : ℕ := dE + dW + dP + dQ + 1

/-- The universal bound `U = KC · X^DU`. -/
def UB (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) (cF cE dE cW dW cP dP cQ dQ : ℕ) (Post : StreamCipher.PostKit) : ℕ :=
  KC cF cE dE cW dW cP dP cQ dQ Post * sizeX P p secK secS zLen t h e ^ DU dE dW dP dQ

theorem le_UB_of {cF cE dE cW dW cP dP cQ dQ : ℕ} {Post : StreamCipher.PostKit} {c d : ℕ}
    (hc : c ≤ KC cF cE dE cW dW cP dP cQ dQ Post) (hd : d ≤ DU dE dW dP dQ) :
    c * sizeX P p secK secS zLen t h e ^ d ≤
      UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post := by
  have hX := one_le_sizeX P p secK secS zLen t h e
  unfold UB
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right hX hd)

theorem X_le_UB {cF cE dE cW dW cP dP cQ dQ : ℕ} {Post : StreamCipher.PostKit} :
    sizeX P p secK secS zLen t h e ≤
      UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post := by
  have := le_UB_of (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
    (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post) (c := 1) (d := 1)
    (by unfold KC; omega) (by unfold DU; omega)
  simpa using this

theorem one_le_UB {cF cE dE cW dW cP dP cQ dQ : ℕ} {Post : StreamCipher.PostKit} :
    1 ≤ UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post :=
  (one_le_sizeX P p secK secS zLen t h e).trans X_le_UB

theorem UB_pow (k : ℕ) {cF cE dE cW dW cP dP cQ dQ : ℕ} {Post : StreamCipher.PostKit} :
    UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post ^ k =
      KC cF cE dE cW dW cP dP cQ dQ Post ^ k *
        sizeX P p secK secS zLen t h e ^ (k * DU dE dW dP dQ) := by
  unfold UB; rw [mul_pow, ← pow_mul, mul_comm (DU dE dW dP dQ) k]

/-- The numeric constant of the inlining factor. -/
def IFc : ℕ := 10 * LDc * fixFactor 0 + 200

/-- The numeric constant of the closed part. -/
def RCc : ℕ := 498960 * 9 * IFc + 99 * IFc + 100

/-- The numeric constant of the DDH and KDF wrappers. -/
def DDc : ℕ := 500000 * RCc

/-- The numeric constant of the cipher adversary. -/
def SSc : ℕ := (InlineFwd.chanFactor 1 * (LDc + 100) + 1) * InlineFwd.wsFactor 0 * 9

variable {cF cE dE cW dW cP dP cQ dQ : ℕ} {Post : StreamCipher.PostKit}

theorem inlF_le (K : EncHandlerKit P p secK secS zLen t h e cE dE) (b : Bool) :
    inlF K cF b ≤ 9 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 5 := by
  have hU := one_le_UB (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
    (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post)
  have hX := X_le_UB (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
    (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post)
  have hk : ∀ v, v ≤ cE * sizeX P p secK secS zLen t h e ^ dE → v ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := fun v hv =>
    hv.trans (le_UB_of (by unfold KC; omega) (by unfold DU; omega))
  have hm := hk _ K.bound_m
  have hs : ∀ o, (K.H b o).states ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) + 1 := fun o => (hk _ (K.bound_states b o)).trans (by omega)
  have hq0 := hk _ K.bound_q₀
  have hq1 := hk _ K.bound_q₁
  have hLD := linDescFactor_le (K.H b) (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) hU hm hs
  have hNA := (NA_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)).trans (Nat.mul_le_mul_left 8 hX)
  have hEB := (EB_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)).trans (Nat.mul_le_mul_left 25 hX)
  have hLB := (LB_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)).trans (Nat.mul_le_mul_left 14 hX)
  have hcF : cF ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := by
    have := le_UB_of (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
      (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
      (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post) (c := cF) (d := 0)
      (by unfold KC; omega) (by unfold DU; omega)
    simpa using this
  have hU1 : (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := by
    calc (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) = (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 1 := (pow_one _).symm
      _ ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := Nat.pow_le_pow_right hU (by norm_num)
  have hIF : initFactorP (K.H b) K.q₀ K.q₁ (LB P p e) 0 (EB P p zLen h) ≤ IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := by
    unfold initFactorP initFactor
    have e1 : IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 = 10 * LDc * fixFactor 0 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 + 200 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := by unfold IFc; ring
    rw [e1]
    have h1 : 10 * linDescFactor (K.H b) * fixFactor 0 ≤ 10 * LDc * fixFactor 0 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := by
      calc 10 * linDescFactor (K.H b) * fixFactor 0 ≤ 10 * (LDc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3) * fixFactor 0 := by
            gcongr
        _ = _ := by ring
    have h2 : K.q₀ + K.q₁ * 2 + 2 * LB P p e + 4 * 2 + 17 + 4 * EB P p zLen h + 21 ≤
        200 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := by omega
    have h3 : 200 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ≤ 200 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := Nat.mul_le_mul_left _ hU1
    omega
  have hN : cF * (NA P p + 1) ≤ 9 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 2 := by
    calc cF * (NA P p + 1) ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) * (9 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post)) := Nat.mul_le_mul hcF (by omega)
      _ = 9 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 2 := by ring
  unfold inlF
  calc _ ≤ IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 * (9 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 2) := Nat.mul_le_mul hIF hN
    _ = 9 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 5 := by ring

theorem redF_le (K : EncHandlerKit P p secK secS zLen t h e cE dE) (b : Bool) :
    redF K cF Post b ≤ RCc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 := by
  have hU := one_le_UB (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
    (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post)
  have hX := X_le_UB (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
    (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post)
  have hc : ∀ c, c ≤ KC cF cE dE cW dW cP dP cQ dQ Post → c ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := fun c hc => by
    have := le_UB_of (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
      (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
      (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post) (c := c) (d := 0) hc
      (by unfold DU; omega)
    simpa using this
  have hD := hc Post.D (by unfold KC; omega)
  have hc0 := hc Post.c₀ (by unfold KC; omega)
  have hc1 := hc Post.c₁ (by unfold KC; omega)
  have hI := inlF_le (cF := cF) (cW := cW) (dW := dW) (cP := cP) (dP := dP) (cQ := cQ)
    (dQ := dQ) (Post := Post) K b
  have hEB := (EB_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)).trans (Nat.mul_le_mul_left 25 hX)
  have hp : ∀ i j, i ≤ j → (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ i ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ j := fun i j hij => Nat.pow_le_pow_right hU hij
  have h5 := hp 5 6 (by norm_num)
  have h1 := hp 1 6 (by norm_num)
  have h2 := hp 2 6 (by norm_num)
  have h0 := hp 0 6 (by norm_num)
  simp only [pow_one, pow_zero] at h1 h0
  unfold redF
  have a1 : 498960 * Post.D * inlF K cF b ≤ 498960 * 9 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 := by
    calc 498960 * Post.D * inlF K cF b ≤ 498960 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) * (9 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 5) := by gcongr
      _ = 498960 * 9 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 := by ring
  have a2 : 11 * inlF K cF b ≤ 99 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 := by
    calc 11 * inlF K cF b ≤ 11 * (9 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 5) := by gcongr
      _ ≤ 11 * (9 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6) := by gcongr
      _ = 99 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 := by ring
  have a3 : Post.c₁ * (2 + 2 * EB P p zLen h) ≤ 52 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 := by
    calc Post.c₁ * (2 + 2 * EB P p zLen h) ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) * (52 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post)) := Nat.mul_le_mul hc1 (by omega)
      _ = 52 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 2 := by ring
      _ ≤ 52 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 := by gcongr
  have e1 : RCc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 = 498960 * 9 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 + 99 * IFc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 + 100 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6 := by
    unfold RCc; ring
  rw [e1]
  omega

theorem ddhFactor_le (K : EncHandlerKit P p secK secS zLen t h e cE dE) (M : Machine)
    (hM : M.cost ≤ cP * sizeX P p secK secS zLen t h e ^ dP) (b : Bool) :
    500000 * M.cost * redF K cF Post b ≤ DDc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 7 := by
  have hMU : M.cost ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := hM.trans (le_UB_of (by unfold KC; omega) (by unfold DU; omega))
  have hR := redF_le (cF := cF) (cW := cW) (dW := dW) (cP := cP) (dP := dP) (cQ := cQ)
    (dQ := dQ) (Post := Post) K b
  calc 500000 * M.cost * redF K cF Post b ≤ 500000 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) * (RCc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6) := by gcongr
    _ = DDc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 7 := by unfold DDc; ring

theorem kdfFactor_le (K : EncHandlerKit P p secK secS zLen t h e cE dE) (M : Machine)
    (hM : M.cost ≤ cQ * sizeX P p secK secS zLen t h e ^ dQ) (b : Bool) :
    500000 * M.cost * redF K cF Post b ≤ DDc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 7 := by
  have hMU : M.cost ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := hM.trans (le_UB_of (by unfold KC; omega) (by unfold DU; omega))
  have hR := redF_le (cF := cF) (cW := cW) (dW := dW) (cP := cP) (dP := dP) (cQ := cQ)
    (dQ := dQ) (Post := Post) K b
  calc 500000 * M.cost * redF K cF Post b ≤ 500000 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) * (RCc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 6) := by gcongr
    _ = DDc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 7 := by unfold DDc; ring

theorem ssFactor_le (KF : FwdHandlerKit P p secK secS zLen t h e cW dW) :
    ssF KF cF ≤ SSc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 7 := by
  have hU := one_le_UB (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
    (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post)
  have hX := X_le_UB (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
    (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post)
  have hk : ∀ v, v ≤ cW * sizeX P p secK secS zLen t h e ^ dW → v ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := fun v hv =>
    hv.trans (le_UB_of (by unfold KC; omega) (by unfold DU; omega))
  have hm := hk _ KF.bound_m
  have hs : ∀ o, (InlineFwd.H₀ KF.Hf o).states ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) + 1 := fun o => by
    have := hk _ (KF.bound_states o)
    have e : (InlineFwd.H₀ KF.Hf o).states = Fintype.card (KF.Hf o).State + 1 := by
      show Fintype.card (Option (KF.Hf o).State) = _
      exact Fintype.card_option
    omega
  have hQ := hk (cW * sizeX P p secK secS zLen t h e ^ dW) le_rfl
  have hLD := linDescFactor_le (InlineFwd.H₀ KF.Hf) (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) hU hm hs
  have hNA := (NA_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)).trans (Nat.mul_le_mul_left 8 hX)
  have hLB := (LB_le (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
    (h := h) (e := e)).trans (Nat.mul_le_mul_left 14 hX)
  have hcF : cF ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := by
    have := le_UB_of (P := P) (p := p) (secK := secK) (secS := secS) (zLen := zLen) (t := t)
      (h := h) (e := e) (cF := cF) (cE := cE) (dE := dE) (cW := cW) (dW := dW) (cP := cP)
      (dP := dP) (cQ := cQ) (dQ := dQ) (Post := Post) (c := cF) (d := 0)
      (by unfold KC; omega) (by unfold DU; omega)
    simpa using this
  have hU1 : (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := by
    calc (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) = (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 1 := (pow_one _).symm
      _ ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := Nat.pow_le_pow_right hU (by norm_num)
  have hU3 : 1 ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := Nat.one_le_pow _ _ hU
  have hLin : linFactor (InlineFwd.H₀ KF.Hf) (cW * sizeX P p secK secS zLen t h e ^ dW)
      (LB P p e) ≤ (LDc + 100) * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := by
    unfold linFactor
    have : cW * sizeX P p secK secS zLen t h e ^ dW + 2 * LB P p e + 4 * 2 + 22 ≤ 100 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) := by
      omega
    have h3 : 100 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ≤ 100 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := Nat.mul_le_mul_left _ hU1
    rw [add_mul]
    omega
  have hF0 : InlineFwd.fwdFactor0 KF.Hf (cW * sizeX P p secK secS zLen t h e ^ dW) (LB P p e) 0
      ≤ (InlineFwd.chanFactor 1 * (LDc + 100) + 1) * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := by
    unfold InlineFwd.fwdFactor0
    calc _ ≤ InlineFwd.chanFactor 1 * ((LDc + 100) * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3) + (2 * 0 + 1) := by gcongr
      _ ≤ InlineFwd.chanFactor 1 * ((LDc + 100) * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3) + 1 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 := by omega
      _ = _ := by ring
  have hN : cF * (NA P p + 1) ≤ 9 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 2 := by
    calc cF * (NA P p + 1) ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) * (9 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post)) := Nat.mul_le_mul hcF (by omega)
      _ = 9 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 2 := by ring
  have hU2 : (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 5 ≤ (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 7 := Nat.pow_le_pow_right hU (by norm_num)
  unfold ssF
  calc _ ≤ (InlineFwd.chanFactor 1 * (LDc + 100) + 1) * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 3 * InlineFwd.wsFactor 0 *
        (9 * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 2) := by gcongr
    _ = SSc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 5 := by unfold SSc; ring
    _ ≤ SSc * (UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post) ^ 7 := Nat.mul_le_mul_left _ hU2

end Poly

/-! ### The reduction hypothesis from the kits -/

/-- **`ElGamal.Reductions` from the kits** with parameter-independent constants: a fetch kit, a
post-processor, and for every valid group the handler kit of the closed challenger, the forwarding
kit and the two preparations. -/
theorem reductions_of_kits {cF : ℕ} (FK : FetchKit cF) (Post : StreamCipher.PostKit)
    (cE dE cW dW cP dP cQ dQ : ℕ)
    (hK : ∀ (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
      (e : Impl Cipher.sig), P.Valid →
      Nonempty (EncHandlerKit P p secK secS zLen t h e cE dE) ∧
      Nonempty (FwdHandlerKit P p secK secS zLen t h e cW dW) ∧
      Nonempty (PreDDHKit P p secK secS zLen t h e cP dP) ∧
      Nonempty (PreKDFKit P p secK secS zLen t h e cQ dQ)) :
    ∃ C d : ℕ, ∀ (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
      (e : Impl Cipher.sig), P.Valid →
      Reductions P p secK secS zLen h e (NumberKit.expSampler P.q t)
        (C * sizeX P p secK secS zLen t h e ^ d) (C * sizeX P p secK secS zLen t h e ^ d)
        (C * sizeX P p secK secS zLen t h e ^ d) := by
  refine ⟨(DDc + SSc) * KC cF cE dE cW dW cP dP cQ dQ Post ^ 7, 7 * DU dE dW dP dQ,
    fun P p secK secS zLen t h e hv A => ?_⟩
  obtain ⟨⟨K⟩, ⟨KF⟩, ⟨Pd⟩, ⟨Pk⟩⟩ := hK P p secK secS zLen t h e hv
  have hF : ∀ F, F ≤ DDc * UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post ^ 7 ∨
      F ≤ SSc * UB P p secK secS zLen t h e cF cE dE cW dW cP dP cQ dQ Post ^ 7 →
      F * A.cost ≤ (DDc + SSc) * KC cF cE dE cW dW cP dP cQ dQ Post ^ 7 *
        sizeX P p secK secS zLen t h e ^ (7 * DU dE dW dP dQ) * A.cost := by
    intro F hF
    refine Nat.mul_le_mul_right _ ?_
    rw [UB_pow] at hF
    rcases hF with hF | hF
    · refine hF.trans ?_
      have : DDc ≤ DDc + SSc := by omega
      calc DDc * (KC cF cE dE cW dW cP dP cQ dQ Post ^ 7 *
            sizeX P p secK secS zLen t h e ^ (7 * DU dE dW dP dQ))
          ≤ (DDc + SSc) * (KC cF cE dE cW dW cP dP cQ dQ Post ^ 7 *
            sizeX P p secK secS zLen t h e ^ (7 * DU dE dW dP dQ)) := by gcongr
        _ = _ := by ring
    · refine hF.trans ?_
      have : SSc ≤ DDc + SSc := by omega
      calc SSc * (KC cF cE dE cW dW cP dP cQ dQ Post ^ 7 *
            sizeX P p secK secS zLen t h e ^ (7 * DU dE dW dP dQ))
          ≤ (DDc + SSc) * (KC cF cE dE cW dW cP dP cQ dQ Post ^ 7 *
            sizeX P p secK secS zLen t h e ^ (7 * DU dE dW dP dQ)) := by gcongr
        _ = _ := by ring
  refine ⟨fun b => machDDH Pd FK K Post b A, fun b => machKDF Pk FK K Post b A,
    machSS FK KF A, fun b => ddhLaw_machDDH Pd FK K Post b A,
    fun b => kdfLaw_machKDF Pk FK K Post b A, ssLaw_machSS FK KF A, fun b => ?_, fun b => ?_, ?_⟩
  · refine (cost_machDDH_le Pd FK K Post b A).trans ?_
    exact hF _ (Or.inl (ddhFactor_le (cW := cW) (dW := dW) (cQ := cQ) (dQ := dQ) K Pd.M
      Pd.cost_le b))
  · refine (cost_machKDF_le Pk FK K Post b A).trans ?_
    exact hF _ (Or.inl (kdfFactor_le (cW := cW) (dW := dW) (cP := cP) (dP := dP) K Pk.M
      Pk.cost_le b))
  · refine (cost_machSS_le FK KF A).trans ?_
    exact hF _ (Or.inr (ssFactor_le (cE := cE) (dE := dE) (cP := cP) (dP := dP) (cQ := cQ)
      (dQ := dQ) KF))

end Foundations.ElGamalR
