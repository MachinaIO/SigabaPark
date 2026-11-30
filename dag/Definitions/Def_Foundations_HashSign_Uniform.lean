import Definitions.Def_Foundations_HashSign_HPMach
import Definitions.Def_Foundations_HashSign_HPre
import Definitions.Def_Foundations_HashSign_SCost3
import Definitions.Def_Foundations_HashSign_PowRed

/-!
# Hash-and-sign (Theorem 13.1) with constants uniform in the parameters

Boneh–Shoup (v0.6), Theorem 13.1 (p. 533). The closed nodes `Foundations.HashSign.*_polyE` state
`∀ secBits pS pH, ∃ K R d e, …`: the constants of the reductions are chosen after the security
levels, so `R := 2^pS.secBits` or `e := pS.secBits + 1` would make the security clause vacuous.
This file shows that the machines of those proofs have constants **uniform** in the parameters:
every constant they use is at most `K · size^D` with `K`, `D` absolute and

  `size secBits pS pH = secBits + |paramsWord pS| + |paramsWord pH| + 1`

(the length of the parameter words, which encode the security levels and the message lengths in
unary; so `size` is the natural input size of the parameters). The degrees in `cost s + cost hI`
and `cost A` are absolute numerals of the existing proofs.

## Main results

* `pb_*`: closure of bounds `x ≤ K · Z^D` (constants, sums, products, powers);
* `costK_ub`, `handK_ub`, `preK_ub`, `postK_ub`, `KS_ub`: the constants of the implementation, of
  the three closed machines of `B_H` and of `B_S` are at most `K · size^D` (`K`, `D` uniform);
* `hReduction_of_specs_explicit`: `HashSignH.hReduction_of_specs` with the constant and the
  degree as explicit functions (`hRedK`, `hRedD`) of the specification constants;
* `hReduction_of_specs_uniform`: kits uniform in the parameters give a collision finder `B_H`
  with uniform constants;
* `sReduction_uniform`, `impl_uniform`: the signature adversary `B_S` and the implementation with
  uniform constants;
* `secure_full_polyE_uniform_of`: the full theorem with uniform constants, from uniform reductions.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignU

open SigabaNeo Foundations Foundations.HashSign

/-! ### Bounds `x ≤ K · Z^D` -/

section PB

variable {Z : ℕ}

theorem pc (a : ℕ) : a ≤ a * Z ^ 0 := by simp

theorem pv : Z ≤ 1 * Z ^ 1 := by simp

theorem pb_add {f g K₁ K₂ D₁ D₂ : ℕ} (hZ : 1 ≤ Z) (hf : f ≤ K₁ * Z ^ D₁) (hg : g ≤ K₂ * Z ^ D₂) :
    f + g ≤ (K₁ + K₂) * Z ^ (D₁ + D₂) := HashSignH.pb_add hZ hf hg

theorem pb_mul {f g K₁ K₂ D₁ D₂ : ℕ} (hf : f ≤ K₁ * Z ^ D₁) (hg : g ≤ K₂ * Z ^ D₂) :
    f * g ≤ (K₁ * K₂) * Z ^ (D₁ + D₂) := HashSignH.pb_mul hf hg

theorem pb_pow {f K D : ℕ} (n : ℕ) (hf : f ≤ K * Z ^ D) : f ^ n ≤ K ^ n * Z ^ (D * n) :=
  HashSignH.pb_pow n hf

theorem pb_mono {f K D D' : ℕ} (hZ : 1 ≤ Z) (h : f ≤ K * Z ^ D) (hD : D ≤ D') :
    f ≤ K * Z ^ D' := HashSignH.pb_mono hZ h hD

theorem pb_le {f g K D : ℕ} (h : f ≤ g) (hg : g ≤ K * Z ^ D) : f ≤ K * Z ^ D := h.trans hg

theorem pb_lin {f a : ℕ} (h : f ≤ a * Z) : f ≤ a * Z ^ 1 := by rw [pow_one]; exact h

end PB

/-! ### The size of the parameters -/

/-- The size of the parameters: `secBits + |paramsWord pS| + |paramsWord pH| + 1`. -/
def size (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) : ℕ :=
  secBits + (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1

/-- The size of the parameters of `H` alone. -/
def sizeH (pH : CRHash.Params) : ℕ := (CRHash.paramsWord pH).length + 1

/-- The size of the parameters of `S` and `H`: `|paramsWord pS| + |paramsWord pH| + 1`. -/
def sizeSH (pS : Signature.Params) (pH : CRHash.Params) : ℕ :=
  (Signature.paramsWord pS).length + (CRHash.paramsWord pH).length + 1

theorem one_le_sizeSH (pS : Signature.Params) (pH : CRHash.Params) : 1 ≤ sizeSH pS pH := by
  unfold sizeSH; omega

theorem sizeSH_le (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    sizeSH pS pH ≤ 1 * size secBits pS pH ^ 1 := by unfold size sizeSH; rw [pow_one]; omega

theorem sizeH_le' (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    sizeH pH ≤ 1 * size secBits pS pH ^ 1 := by unfold size sizeH; rw [pow_one]; omega

theorem one_le_size (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    1 ≤ size secBits pS pH := by unfold size; omega

theorem one_le_sizeH (pH : CRHash.Params) : 1 ≤ sizeH pH := by unfold sizeH; omega

theorem sizeH_le (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    sizeH pH ≤ size secBits pS pH := by unfold size sizeH; omega

theorem len_encFinset_le (pH : CRHash.Params) :
    (encFinset pH.msgLens).length ≤ (CRHash.paramsWord pH).length := by
  unfold CRHash.paramsWord
  rw [ElGamalR.length_encodeTuple]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem len_pwP_le (secBits : ℕ) (pH : CRHash.Params) :
    (Signature.paramsWord (HashSign.params secBits pH)).length ≤
      2 * secBits + (CRHash.paramsWord pH).length + 1 := by
  have h := len_encFinset_le pH
  unfold Signature.paramsWord HashSign.params
  rw [ElGamalR.length_encodeTuple]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unary,
    List.length_replicate]
  have h2 : (encFinset pH.msgLens).length * 2 + 1 ≤ (CRHash.paramsWord pH).length := by
    unfold CRHash.paramsWord
    rw [ElGamalR.length_encodeTuple]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  omega

theorem maxMsg_le (pH : CRHash.Params) :
    pH.msgLens.sup id ≤ (encFinset pH.msgLens).length :=
  Finset.sup_le fun _ hl => ElGamalM.le_length_encFinset hl

theorem sum_msgLens_le (pH : CRHash.Params) :
    (pH.msgLens.toList.map (· + 11)).sum ≤ 11 * (encFinset pH.msgLens).length := by
  have hp := ((Finset.sort_perm_toList pH.msgLens (· ≤ ·)).map (· + 11)).sum_eq
  rw [← hp, encFinset, ElGamalR.length_encodeTuple, List.map_map]
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro x _
  simp [unary]
  omega

theorem len_pS0 : (Signature.paramsWord HashSignHQ.pS0).length ≤ 2 := by
  unfold Signature.paramsWord HashSignHQ.pS0
  rw [ElGamalR.length_encodeTuple]
  simp [encFinset, ElGamalR.length_encodeTuple, unary]

section Base

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)

theorem Pk_le : HashSignS.Pk secBits pS pH ≤ 27 * size secBits pS pH ^ 1 := by
  have h1 := len_encFinset_le pH
  have h2 := len_pwP_le secBits pH
  have h3 := maxMsg_le pH
  have h4 := sum_msgLens_le pH
  unfold HashSignS.Pk HashSignS.maxMsg size
  rw [pow_one]
  omega

theorem Pp_le : HashSignM.Pp secBits pS pH ≤ 22 * size secBits pS pH ^ 1 := by
  have h1 := len_encFinset_le pH
  have h2 := len_pwP_le secBits pH
  unfold HashSignM.Pp HashSignM.pwP HashSignM.pwS HashSignM.pwH size
  rw [pow_one]
  omega

theorem Pp0_le : HashSignM.Pp 0 pS pH ≤ 16 * sizeSH pS pH ^ 1 := by
  have h1 := len_encFinset_le pH
  have h2 := len_pwP_le 0 pH
  unfold HashSignM.Pp HashSignM.pwP HashSignM.pwS HashSignM.pwH sizeSH
  rw [pow_one]
  omega

theorem PpH_le : HashSignM.Pp 0 HashSignHQ.pS0 pH ≤ 16 * sizeH pH ^ 1 := by
  have h1 := len_encFinset_le pH
  have h2 := len_pwP_le 0 pH
  have h3 := len_pS0
  unfold HashSignM.Pp HashSignM.pwP HashSignM.pwS HashSignM.pwH sizeH
  rw [pow_one]
  omega

theorem cE_le : HashSignH.cE pH ≤ 39 * size secBits pS pH ^ 1 := by
  have h1 := len_encFinset_le pH
  have h3 := maxMsg_le pH
  unfold HashSignH.cE HashSignH.maxMsg size
  rw [pow_one]
  omega

theorem maxMsgH_le : HashSignH.maxMsg pH ≤ 1 * size secBits pS pH ^ 1 := by
  have h1 := len_encFinset_le pH
  have h3 := maxMsg_le pH
  unfold HashSignH.maxMsg size
  rw [pow_one]
  omega

theorem cL_le : HashSignH.cL secBits pH ≤ 22 * size secBits pS pH ^ 1 := by
  have h2 := len_pwP_le secBits pH
  unfold HashSignH.cL size
  rw [pow_one]
  omega

end Base

/-! ### The constants are polynomial in the size

Each proof unfolds the constant down to the base quantities bounded above (`Pk`, `Pp`, `cE`, `cL`,
`maxMsg`, the sizes) and closes the bound by the closure lemmas `pb_*`; the constant `K` and the
degree `D` it builds are closed terms in numerals only, so they do not depend on the parameters. -/

theorem factK_ub (ops ops' K d : ℕ) : ∃ K' D' : ℕ, ∀ Z c : ℕ, 1 ≤ Z → c ≤ K * Z ^ d →
    HashSignS.factK ops ops' c ≤ K' * Z ^ D' := by
  apply Exists.intro; apply Exists.intro
  intro Z c hS hc
  unfold HashSignS.factK
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

theorem cO_ub : ∃ K D : ℕ, ∀ secBits pS pH,
    HashSignS.cO secBits pS pH ≤ K * size secBits pS pH ^ D := by
  apply Exists.intro; apply Exists.intro
  intro secBits pS pH
  have hS := one_le_size secBits pS pH
  have hPk := Pk_le secBits pS pH
  unfold HashSignS.cO HashSignS.cC HashSignS.cT HashSignS.cP HashSignS.cN
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

theorem cI_ub : ∃ K D : ℕ, ∀ secBits pS pH,
    HashSignS.cI secBits pS pH ≤ K * size secBits pS pH ^ D := by
  apply Exists.intro; apply Exists.intro
  intro secBits pS pH
  have hS := one_le_size secBits pS pH
  have hPk := Pk_le secBits pS pH
  unfold HashSignS.cI HashSignS.cI1 HashSignS.cI2 HashSignS.a1 HashSignS.b1 HashSignS.cLa
    HashSignS.cN
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

theorem KS_ub : ∃ K D : ℕ, ∀ secBits pS pH,
    HashSignS.KS secBits pS pH ≤ K * size secBits pS pH ^ D := by
  obtain ⟨KO, DO, hO⟩ := cO_ub
  obtain ⟨KI, DI, hI⟩ := cI_ub
  obtain ⟨K5, D5, h5⟩ := factK_ub 5 1 KO DO
  obtain ⟨K2, D2, h2⟩ := factK_ub 2 3 KI DI
  apply Exists.intro; apply Exists.intro
  intro secBits pS pH
  have hS := one_le_size secBits pS pH
  have hPk := Pk_le secBits pS pH
  have hf5 := h5 _ _ hS (hO secBits pS pH)
  have hf2 := h2 _ _ hS (hI secBits pS pH)
  unfold HashSignS.KS HashSignS.cNx HashSignS.cLa HashSignS.cN
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

theorem costK_ub : ∃ K D : ℕ, ∀ secBits pS pH,
    HashSignM.costK secBits pS pH ≤ K * size secBits pS pH ^ D := by
  apply Exists.intro; apply Exists.intro
  intro secBits pS pH
  have hS := one_le_size secBits pS pH
  have hP := Pp_le secBits pS pH
  unfold HashSignM.costK
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

theorem handK_ub : ∃ K D : ℕ, ∀ secBits pS pH,
    HashSignHH.handK secBits pS pH ≤ K * size secBits pS pH ^ D := by
  apply Exists.intro; apply Exists.intro
  intro secBits pS pH
  have hS := one_le_size secBits pS pH
  have hP := Pp_le secBits pS pH
  have hE := cE_le secBits pS pH
  unfold HashSignHH.handK HashSignHH.handK0
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

theorem preK_ub : ∃ K D : ℕ, ∀ pS pH, HashSignPre.preK pS pH ≤ K * sizeSH pS pH ^ D := by
  apply Exists.intro; apply Exists.intro
  intro pS pH
  have hS := one_le_sizeSH pS pH
  have hP := Pp0_le pS pH
  unfold HashSignPre.preK
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

theorem postK_ub : ∃ K D : ℕ, ∀ pH, HashSignHQ.postK pH ≤ K * sizeH pH ^ D := by
  apply Exists.intro; apply Exists.intro
  intro pH
  have hS := one_le_sizeH pH
  have hP := PpH_le pH
  unfold HashSignHQ.postK HashSignHQ.postK0
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

/-! ### The collision finder `B_H` with explicit constants -/

/-- The degree of `HashSignH.hReduction_of_specs` (in `cost s + cost hI` and in `cost A`). -/
def hRedD (d₁ d₂ d₃ : ℕ) : ℕ := d₂ + (((2 * d₁ + 2) * 6 + 1) + 3 * d₃)

/-- The constant of `HashSignH.hReduction_of_specs`, as a function of the specification
constants. -/
def hRedK (secBits : ℕ) (pH : CRHash.Params) (c₁ c₂ c₃ d₁ d₂ d₃ : ℕ) : ℕ :=
  500000 * c₂ * (500000 * (111 * (60 * (36 * ((GGMRoutine.KD + 5703) *
    (HashSignH.maxMsg pH + 1 + HashSignH.cE pH + c₁) ^ 6)) +
    (GGMRoutine.KD + 5703) * (HashSignH.maxMsg pH + 1 + HashSignH.cE pH + c₁) ^ 6 +
    2 * HashSignH.cL secBits pH + 46 + 4 * HashSignH.cE pH)) *
    (c₃ * (4 + 2 * HashSignH.cE pH) ^ d₃)) * 3 ^ hRedD d₁ d₂ d₃

open HashSignH in
/-- **`HashSignH.hReduction_of_specs` with explicit constants** (the same proof). -/
theorem hReduction_of_specs_explicit (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
    {c₁ d₁ c₂ d₂ c₃ d₃ : ℕ} (hH : HandlerSpec secBits pS pH c₁ d₁) (hP : PreSpec pS pH c₂ d₂)
    (hQ : PostSpec pH c₃ d₃) :
    ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ hRedK secBits pH c₁ c₂ c₃ d₁ d₂ d₃ * (Signature.cost s + CRHash.cost hI) ^
          hRedD d₁ d₂ d₃ * A.cost ^ hRedD d₁ d₂ d₃ := by
  -- the constants
  obtain ⟨cR, hcR⟩ : ∃ c : ℕ, GGMRoutine.KD + 5703 = c := ⟨_, rfl⟩
  obtain ⟨KE, hKE⟩ : ∃ c : ℕ, c = cE pH := ⟨_, rfl⟩
  obtain ⟨KW, hKW⟩ : ∃ c : ℕ, c = maxMsg pH + 1 + KE + c₁ := ⟨_, rfl⟩
  obtain ⟨DW, hDW⟩ : ∃ c : ℕ, c = 2 * d₁ + 2 := ⟨_, rfl⟩
  obtain ⟨KQ, hKQ⟩ : ∃ c : ℕ, c = cR * KW ^ 6 := ⟨_, rfl⟩
  obtain ⟨DQ, hDQ⟩ : ∃ c : ℕ, c = DW * 6 := ⟨_, rfl⟩
  obtain ⟨KI, hKI⟩ : ∃ c : ℕ, c = 60 * (36 * KQ) + KQ + 2 * cL secBits pH + 46 + 4 * KE :=
    ⟨_, rfl⟩
  obtain ⟨KP, hKP⟩ : ∃ c : ℕ, c = c₃ * (4 + 2 * KE) ^ d₃ := ⟨_, rfl⟩
  obtain ⟨Dt, hDt⟩ : ∃ c : ℕ, c = d₂ + ((DQ + 1) + 3 * d₃) := ⟨_, rfl⟩
  obtain ⟨Kt, hKt⟩ : ∃ c : ℕ, c = 500000 * c₂ * (500000 * (111 * KI) * KP) := ⟨_, rfl⟩
  have eK : hRedK secBits pH c₁ c₂ c₃ d₁ d₂ d₃ = Kt * 3 ^ Dt := by
    unfold hRedK hRedD; subst_vars; rfl
  have eD : hRedD d₁ d₂ d₃ = Dt := by unfold hRedD; subst_vars; rfl
  rw [eK, eD]
  intro s hI A
  -- the machines
  obtain ⟨N, hN⟩ : ∃ n : ℕ, n = A.time + 1 := ⟨_, rfl⟩
  obtain ⟨M, hMlaw, hMcost⟩ := hH s hI N
  obtain ⟨m, R, hruns, hlin⟩ := GGMRoutine.routine_of_machine_main (maxMsg pH) (EH pH s hI N) M
    encH (GoodH pH s hI N) (fun C st => hF secBits pS pH s hI (some N) C st) (length_encH_le N)
    hMlaw
  rw [hcR] at hruns hlin
  obtain ⟨W, hW⟩ : ∃ c : ℕ, c = maxMsg pH + EH pH s hI N + M.cost + 1 := ⟨_, rfl⟩
  rw [← hW] at hruns hlin
  obtain ⟨q₀, hq₀⟩ : ∃ c : ℕ, c = cR * W ^ 6 := ⟨_, rfl⟩
  rw [← hq₀] at hruns hlin
  obtain ⟨Pre, hPreLaw, hPreCost⟩ := hP s hI
  obtain ⟨k, hk⟩ : ∃ c : ℕ, c = A.time + 2 + 2 * EH pH s hI N := ⟨_, rfl⟩
  obtain ⟨Post, hPostLaw, hPostCost⟩ := hQ s hI k
  refine ⟨machBH secBits pH s hI Pre Post A R N q₀, ?_, ?_⟩
  · refine hReductionLaw_machBH A Pre Post R N q₀ (by omega) hPreLaw hruns ?_
    intro o st hg ho
    refine hPostLaw N o st hg ?_
    rw [ElGamalR.length_pairOut]
    have := length_encH_le N st hg
    omega
  -- the cost
  obtain ⟨X, hX⟩ : ∃ c : ℕ, c = Signature.cost s + CRHash.cost hI := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ c : ℕ, c = A.cost := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ c : ℕ, c = 3 * X * a := ⟨_, rfl⟩
  rw [← hX]
  rw [← hX] at hMcost hPreCost hPostCost
  rw [← ha]
  have hX1 : 1 ≤ X := hX ▸ cost_pos' s hI
  have ha1 : 1 ≤ a := ha ▸ A.one_le_cost
  have hTa : A.time ≤ a := by rw [ha]; unfold Machine.cost; omega
  have h3a : 3 ≤ 3 * a := by omega
  have hXZ : X ≤ Z := by
    have := Nat.mul_le_mul_left X (show 1 ≤ 3 * a by omega)
    rw [hZ, mul_comm 3 X, mul_assoc]; omega
  have hZa : 3 * a ≤ Z := by
    have := Nat.mul_le_mul_right (3 * a) hX1
    rw [hZ, mul_comm 3 X, mul_assoc]; omega
  have haZ : a ≤ Z := by omega
  have hZ1 : 1 ≤ Z := ha1.trans haZ
  have hNZ : N + 1 ≤ Z := by rw [hN]; omega
  have hZZ : Z ≤ Z ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left Z hZ1
  have hV : X * (N + 1) ≤ 1 * Z ^ 2 := by rw [one_mul, sq]; exact Nat.mul_le_mul hXZ hNZ
  -- the encoded states
  have hEH : EH pH s hI N ≤ KE * Z ^ 2 := by
    rw [hKE]
    exact (EH_le pH s hI N).trans (Nat.mul_le_mul_left _ (by rw [← hX]; simpa using hV))
  -- the handler machine
  have hMc : M.cost ≤ c₁ * Z ^ (2 * d₁) := by
    refine hMcost.trans (Nat.mul_le_mul_left _ ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by simpa using hV) _
  -- the routine
  have hWb : W ≤ KW * Z ^ DW := by
    have h1 : maxMsg pH ≤ maxMsg pH * Z ^ DW :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hZ1)
    have h1' : 1 ≤ 1 * Z ^ DW := by rw [one_mul]; exact Nat.one_le_pow _ _ hZ1
    have h2 := pb_mono hZ1 hEH (show 2 ≤ DW by omega)
    have h3 := pb_mono hZ1 hMc (show 2 * d₁ ≤ DW by omega)
    rw [hW, hKW, add_mul, add_mul, add_mul]
    omega
  have hq : q₀ ≤ KQ * Z ^ DQ := by
    rw [hq₀, hKQ, hDQ, mul_assoc]
    exact Nat.mul_le_mul_left _ (pb_pow 6 hWb)
  have hlin2 : linDescFactor (fun _ : Fin 2 => R) ≤ (36 * KQ) * Z ^ DQ := by
    calc linDescFactor (fun _ : Fin 2 => R) ≤ 36 * linDescFactor (fun _ : Fin 1 => R) :=
          linDescFactor_two R
      _ ≤ 36 * q₀ := Nat.mul_le_mul_left _ hlin
      _ ≤ 36 * (KQ * Z ^ DQ) := Nat.mul_le_mul_left _ hq
      _ = _ := by ring
  -- the inlining
  have hDQ2 : 2 ≤ DQ := by omega
  have hZD : Z ^ 2 ≤ Z ^ DQ := Nat.pow_le_pow_right hZ1 hDQ2
  have hZ1D : 1 ≤ Z ^ DQ := Nat.one_le_pow _ _ hZ1
  have hL : ansCap secBits pH s hI ≤ cL secBits pH * Z ^ DQ :=
    (ansCap_le secBits pH s hI).trans
      (Nat.mul_le_mul_left _ (by rw [← hX]; exact hXZ.trans (hZZ.trans hZD)))
  have hinit : initFactorP (fun _ : Fin 2 => R) q₀ 0 (ansCap secBits pH s hI) ([] : List Bool).length
      (EH pH s hI N) ≤ KI * Z ^ DQ := by
    unfold initFactorP initFactor
    simp only [List.length_nil, fixFactor_zero]
    have h4 : EH pH s hI N ≤ KE * Z ^ DQ := hEH.trans (Nat.mul_le_mul_left _ hZD)
    rw [hKI]
    generalize Z ^ DQ = P at *
    have e : (60 * (36 * KQ) + KQ + 2 * cL secBits pH + 46 + 4 * KE) * P =
        60 * (36 * KQ * P) + KQ * P + 2 * (cL secBits pH * P) + 46 * P + 4 * (KE * P) := by ring
    rw [e]
    omega
  have hInl : (inlH secBits pH s hI A R N q₀).cost ≤ (111 * KI) * Z ^ (DQ + 1) := by
    unfold inlH
    calc _ ≤ initFactorP (fun _ : Fin 2 => R) q₀ 0 (ansCap secBits pH s hI) ([] : List Bool).length
          (EH pH s hI N) * (Fetch.fetch A).cost :=
          Machine.cost_inlineOracleInitP_le (Fetch.fetch A) (fun _ : Fin 2 => R) [] (EH pH s hI N) q₀
            0 (ansCap secBits pH s hI)
      _ ≤ (KI * Z ^ DQ) * (111 * a) := Nat.mul_le_mul hinit (ha ▸ Fetch.cost_fetch_le A)
      _ ≤ (KI * Z ^ DQ) * (111 * Z) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  -- the post-processing
  have hkb : X * (k + 1) ≤ (4 + 2 * KE) * Z ^ 3 := by
    have h1 : k + 1 ≤ (4 + 2 * KE) * Z ^ 2 := by
      rw [hk]
      have : A.time + 3 ≤ 4 * Z ^ 2 := by omega
      have e : (4 + 2 * KE) * Z ^ 2 = 4 * Z ^ 2 + 2 * (KE * Z ^ 2) := by ring
      rw [e]
      omega
    calc X * (k + 1) ≤ Z * ((4 + 2 * KE) * Z ^ 2) := Nat.mul_le_mul hXZ h1
      _ = _ := by ring
  have hPo : Post.cost ≤ KP * Z ^ (3 * d₃) := by
    refine hPostCost.trans ?_
    rw [hKP, mul_assoc]
    exact Nat.mul_le_mul_left _ (pb_pow d₃ hkb)
  have hPr : Pre.cost ≤ c₂ * Z ^ d₂ :=
    hPreCost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hXZ _))
  -- the chain
  have hB : (machBH secBits pH s hI Pre Post A R N q₀).cost ≤ Kt * Z ^ Dt := by
    unfold machBH
    have c1 := Machine.cost_andThenLin_le_mul (inlH secBits pH s hI A R N q₀) Post
    have c2 := Machine.cost_andThenLin_le_mul Pre ((inlH secBits pH s hI A R N q₀).andThenLin Post)
    have i1 : (inlH secBits pH s hI A R N q₀).cost * Post.cost ≤
        ((111 * KI) * KP) * Z ^ ((DQ + 1) + 3 * d₃) := pb_mul hInl hPo
    have i2 : Pre.cost * ((inlH secBits pH s hI A R N q₀).andThenLin Post).cost ≤
        (c₂ * (500000 * ((111 * KI) * KP))) * Z ^ (d₂ + ((DQ + 1) + 3 * d₃)) := by
      refine pb_mul hPr ?_
      calc ((inlH secBits pH s hI A R N q₀).andThenLin Post).cost
          ≤ 500000 * (inlH secBits pH s hI A R N q₀).cost * Post.cost := c1
        _ = 500000 * ((inlH secBits pH s hI A R N q₀).cost * Post.cost) := by ring
        _ ≤ 500000 * (((111 * KI) * KP) * Z ^ ((DQ + 1) + 3 * d₃)) := Nat.mul_le_mul_left _ i1
        _ = _ := by ring
    calc _ ≤ 500000 * Pre.cost * ((inlH secBits pH s hI A R N q₀).andThenLin Post).cost := c2
      _ = 500000 * (Pre.cost * ((inlH secBits pH s hI A R N q₀).andThenLin Post).cost) := by ring
      _ ≤ 500000 * ((c₂ * (500000 * ((111 * KI) * KP))) * Z ^ (d₂ + ((DQ + 1) + 3 * d₃))) :=
          Nat.mul_le_mul_left _ i2
      _ = Kt * Z ^ Dt := by rw [hKt, hDt]; ring
  refine hB.trans (le_of_eq ?_)
  rw [hZ, mul_pow, mul_pow]
  ring

/-! ### Monotonicity -/

theorem mono4 {S c a K K' D D' d d' e e' : ℕ} (hS : 1 ≤ S) (hc : 1 ≤ c) (ha : 1 ≤ a)
    (hK : K' ≤ K) (hD : D' ≤ D) (hd : d' ≤ d) (he : e' ≤ e) :
    K' * S ^ D' * c ^ d' * a ^ e' ≤ K * S ^ D * c ^ d * a ^ e :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK (Nat.pow_le_pow_right hS hD))
    (Nat.pow_le_pow_right hc hd)) (Nat.pow_le_pow_right ha he)

theorem handlerSpec_mono {secBits : ℕ} {pS : Signature.Params} {pH : CRHash.Params} {c c' d : ℕ}
    (h : HashSignH.HandlerSpec secBits pS pH c d) (hc : c ≤ c') :
    HashSignH.HandlerSpec secBits pS pH c' d := fun s hI N => by
  obtain ⟨M, h1, h2⟩ := h s hI N
  exact ⟨M, h1, h2.trans (Nat.mul_le_mul_right _ hc)⟩

theorem preSpec_mono {pS : Signature.Params} {pH : CRHash.Params} {c c' d : ℕ}
    (h : HashSignH.PreSpec pS pH c d) (hc : c ≤ c') : HashSignH.PreSpec pS pH c' d := fun s hI => by
  obtain ⟨M, h1, h2⟩ := h s hI
  exact ⟨M, h1, h2.trans (Nat.mul_le_mul_right _ hc)⟩

theorem postSpec_mono {pH : CRHash.Params} {c c' d : ℕ}
    (h : HashSignH.PostSpec pH c d) (hc : c ≤ c') : HashSignH.PostSpec pH c' d := fun s hI k => by
  obtain ⟨M, h1, h2⟩ := h s hI k
  exact ⟨M, h1, h2.trans (Nat.mul_le_mul_right _ hc)⟩

/-! ### The three closed machines of `B_H` with uniform constants -/

/-- **The closed handler machines** with a constant `c · size^D`, `c`, `D`, `d` uniform. -/
theorem hHandler_uniform : ∃ c D d : ℕ, ∀ secBits pS pH,
    HashSignH.HandlerSpec secBits pS pH (c * size secBits pS pH ^ D) d := by
  obtain ⟨K, D, hK⟩ := handK_ub
  exact ⟨K, D, 32, fun secBits pS pH =>
    handlerSpec_mono (HashSignHH.handlerSpec secBits pS pH) (hK secBits pS pH)⟩

/-- **The preparation machines** with a constant `c · sizeSH^D`, `c`, `D`, `d` uniform. -/
theorem hPre_uniform : ∃ c D d : ℕ, ∀ pS pH,
    HashSignH.PreSpec pS pH (c * sizeSH pS pH ^ D) d := by
  obtain ⟨K, D, hK⟩ := preK_ub
  exact ⟨K, D, 10, fun pS pH => preSpec_mono (HashSignPre.preSpec pS pH) (hK pS pH)⟩

/-- **The post-processing machines** with a constant `c · sizeH^D`, `c`, `D`, `d` uniform. -/
theorem hPost_uniform : ∃ c D d : ℕ, ∀ pH,
    HashSignH.PostSpec pH (c * sizeH pH ^ D) d := by
  obtain ⟨K, D, hK⟩ := postK_ub
  exact ⟨K, D, 28, fun pH => postSpec_mono (HashSignHQ.postSpec pH) (hK pH)⟩

/-! ### The reductions with uniform constants -/

/-- **The collision finder `B_H` from uniform kits**, with uniform constants. -/
theorem hReduction_of_specs_uniform {c₁ D₁ d₁ c₂ D₂ d₂ c₃ D₃ d₃ : ℕ}
    (hH : ∀ secBits pS pH, HashSignH.HandlerSpec secBits pS pH (c₁ * size secBits pS pH ^ D₁) d₁)
    (hP : ∀ pS pH, HashSignH.PreSpec pS pH (c₂ * sizeSH pS pH ^ D₂) d₂)
    (hQ : ∀ pH, HashSignH.PostSpec pH (c₃ * sizeH pH ^ D₃) d₃) :
    ∃ K D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d *
          A.cost ^ e := by
  have hb : ∃ K D : ℕ, ∀ secBits pS pH, hRedK secBits pH (c₁ * size secBits pS pH ^ D₁)
      (c₂ * sizeSH pS pH ^ D₂) (c₃ * sizeH pH ^ D₃) d₁ d₂ d₃ ≤ K * size secBits pS pH ^ D := by
    apply Exists.intro; apply Exists.intro
    intro secBits pS pH
    have hS := one_le_size secBits pS pH
    have h1 := maxMsgH_le secBits pS pH
    have h2 := cE_le secBits pS pH
    have h3 := cL_le secBits pS pH
    have h4 := sizeSH_le secBits pS pH
    have h5 := sizeH_le' secBits pS pH
    unfold hRedK
    repeat' (first | with_reducible assumption | with_reducible exact pv |
      with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
      exact pc _)
  obtain ⟨K, D, hK⟩ := hb
  refine ⟨K, D, hRedD d₁ d₂ d₃, hRedD d₁ d₂ d₃, fun secBits pS pH s hI A => ?_⟩
  obtain ⟨B, hB, hc⟩ := hReduction_of_specs_explicit secBits pS pH (hH secBits pS pH) (hP pS pH)
    (hQ pH) s hI A
  exact ⟨B, hB, hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hK secBits pS pH)))⟩

/-- **The signature adversary `B_S`** with uniform constants. -/
theorem sReduction_uniform :
    ∃ K D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine 1,
      SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d *
          A.cost ^ e := by
  obtain ⟨K, D, hK⟩ := KS_ub
  refine ⟨K * 2 ^ 43, D, 43, 43, fun secBits pS pH s hI A =>
    ⟨HashSignS.machBS secBits pS pH s hI A, HashSignS.sReductionLaw_machBS secBits pS pH s hI A,
      ?_⟩⟩
  have hc := HashSignS.cost_machBS_le secBits pS pH s hI A
  have hX : 1 ≤ Signature.cost s + CRHash.cost hI := HashSignH.cost_pos' s hI
  have ha := A.one_le_cost
  have hYle : HashSignS.Yc s hI A ≤ 2 * (Signature.cost s + CRHash.cost hI) * A.cost := by
    unfold HashSignS.Yc; nlinarith
  calc (HashSignS.machBS secBits pS pH s hI A).cost
      ≤ HashSignS.KS secBits pS pH * HashSignS.Yc s hI A ^ 43 := hc
    _ ≤ (K * size secBits pS pH ^ D) * (2 * (Signature.cost s + CRHash.cost hI) * A.cost) ^ 43 :=
        Nat.mul_le_mul (hK secBits pS pH) (Nat.pow_le_pow_left hYle 43)
    _ = K * 2 ^ 43 * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ 43 *
          A.cost ^ 43 := by ring

/-- **The machines of hash-and-sign** with uniform constants. -/
theorem impl_uniform :
    ∃ K D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      IsHashSignImpl secBits pS pH s hI impl ∧
        Signature.cost impl ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d := by
  obtain ⟨K, D, hK⟩ := costK_ub
  exact ⟨K, D, 16, fun secBits pS pH s hI => ⟨HashSignM.impl secBits pS pH s hI,
    HashSignM.isHashSignImpl, HashSignM.cost_le.trans (Nat.mul_le_mul_right _ (hK secBits pS pH))⟩⟩

/-! ### Theorem 13.1 with uniform constants -/

/-- **Theorem 13.1 with uniform constants, reductions polynomial in the adversary.** -/
theorem secure_full_polyE_uniform_of
    (hImpl : ∃ K D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      IsHashSignImpl secBits pS pH s hI impl ∧
        Signature.cost impl ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d)
    (hSR : ∃ K D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine 1,
      SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d *
          A.cost ^ e)
    (hHR : ∃ K D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d *
          A.cost ^ e) :
    ∃ K R D d e : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      IsHashSignImpl secBits pS pH s hI impl ∧
      Signature.cost impl ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d ∧
      (CRHash.WellDefined pH hI → DigestIsMsg pS pH → Signature.Correct pS s →
        Signature.Correct (params secBits pH) impl) ∧
      (CRHash.WellDefined pH hI → DigestIsMsg pS pH →
        Signature.Secure pS s → CRHash.CollisionResistant pH hI →
        2 ^ (e * secBits + 1) * (R * size secBits pS pH ^ D *
          (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pS.secBits →
        2 ^ (e * secBits + 1) * (R * size secBits pS pH ^ D *
          (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pH.secBits →
        Signature.Secure (params secBits pH) impl) := by
  obtain ⟨K, D, d, hK⟩ := hImpl
  obtain ⟨K₁, D₁, d₁, e₁, h₁⟩ := hSR
  obtain ⟨K₂, D₂, d₂, e₂, h₂⟩ := hHR
  refine ⟨K, K₁ + K₂, D + D₁ + D₂, d + d₁ + d₂, e₁ + e₂ + 1, fun secBits pS pH s hI => ?_⟩
  obtain ⟨impl, h, hc⟩ := hK secBits pS pH s hI
  have hS := one_le_size secBits pS pH
  have hc1 : 1 ≤ Signature.cost s + CRHash.cost hI := HashSignH.cost_pos' s hI
  refine ⟨impl, h, ?_, fun hwd hdm hC => correct_of_isHashSignImpl h hwd hdm hC,
    fun hwd hdm hSs hH hRS hRH => ?_⟩
  · have := mono4 (a := 1) (e := 0) (e' := 0) hS hc1 le_rfl (le_refl K)
      (show D ≤ D + D₁ + D₂ by omega) (show d ≤ d + d₁ + d₂ by omega) le_rfl
    simp only [pow_zero, mul_one] at this
    exact hc.trans this
  refine secure_of_reductions_pow h hwd hdm hSs hH _ _ (e₁ + e₂ + 1) (by omega) hRS hRH
    fun A => ?_
  obtain ⟨BS, hBS, hcS⟩ := h₁ secBits pS pH s hI A
  obtain ⟨BH, hBH, hcH⟩ := h₂ secBits pS pH s hI A
  have ha := A.one_le_cost
  refine ⟨BS, BH, hBS, hBH, hcS.trans ?_, hcH.trans ?_⟩
  · exact mono4 hS hc1 ha (by omega) (by omega) (by omega) (by omega)
  · exact mono4 hS hc1 ha (by omega) (by omega) (by omega) (by omega)

/-- **Theorem 13.1 with uniform constants, reductions linear in the adversary.** -/
theorem secure_full_poly_uniform_of
    (hImpl : ∃ K D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      IsHashSignImpl secBits pS pH s hI impl ∧
        Signature.cost impl ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d)
    (hSR : ∃ K D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine 1,
      SReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d * A.cost)
    (hHR : ∃ K D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d * A.cost) :
    ∃ K R D d : ℕ, ∀ (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
      (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      IsHashSignImpl secBits pS pH s hI impl ∧
      Signature.cost impl ≤ K * size secBits pS pH ^ D * (Signature.cost s + CRHash.cost hI) ^ d ∧
      (CRHash.WellDefined pH hI → DigestIsMsg pS pH → Signature.Correct pS s →
        Signature.Correct (params secBits pH) impl) ∧
      (CRHash.WellDefined pH hI → DigestIsMsg pS pH →
        Signature.Secure pS s → CRHash.CollisionResistant pH hI →
        2 ^ (secBits + 1) * (R * size secBits pS pH ^ D *
          (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pS.secBits →
        2 ^ (secBits + 1) * (R * size secBits pS pH ^ D *
          (Signature.cost s + CRHash.cost hI) ^ d) ≤ 2 ^ pH.secBits →
        Signature.Secure (params secBits pH) impl) := by
  obtain ⟨K, D, d, hK⟩ := hImpl
  obtain ⟨K₁, D₁, d₁, h₁⟩ := hSR
  obtain ⟨K₂, D₂, d₂, h₂⟩ := hHR
  refine ⟨K, K₁ + K₂, D + D₁ + D₂, d + d₁ + d₂, fun secBits pS pH s hI => ?_⟩
  obtain ⟨impl, h, hc⟩ := hK secBits pS pH s hI
  have hS := one_le_size secBits pS pH
  have hc1 : 1 ≤ Signature.cost s + CRHash.cost hI := HashSignH.cost_pos' s hI
  refine ⟨impl, h, ?_, fun hwd hdm hC => correct_of_isHashSignImpl h hwd hdm hC,
    fun hwd hdm hSs hH hRS hRH => ?_⟩
  · have := mono4 (a := 1) (e := 0) (e' := 0) hS hc1 le_rfl (le_refl K)
      (show D ≤ D + D₁ + D₂ by omega) (show d ≤ d + d₁ + d₂ by omega) le_rfl
    simp only [pow_zero, mul_one] at this
    exact hc.trans this
  refine secure_of_reductions h hwd hdm hSs hH _ _ hRS hRH fun A => ?_
  obtain ⟨BS, hBS, hcS⟩ := h₁ secBits pS pH s hI A
  obtain ⟨BH, hBH, hcH⟩ := h₂ secBits pS pH s hI A
  have ha := A.one_le_cost
  refine ⟨BS, BH, hBS, hBH, hcS.trans ?_, hcH.trans ?_⟩
  · have := mono4 (e := 1) (e' := 1) hS hc1 ha (show K₁ ≤ K₁ + K₂ by omega)
      (show D₁ ≤ D + D₁ + D₂ by omega) (show d₁ ≤ d + d₁ + d₂ by omega) le_rfl
    simpa only [pow_one] using this
  · have := mono4 (e := 1) (e' := 1) hS hc1 ha (show K₂ ≤ K₁ + K₂ by omega)
      (show D₂ ≤ D + D₁ + D₂ by omega) (show d₂ ≤ d + d₁ + d₂ by omega) le_rfl
    simpa only [pow_one] using this

end Foundations.HashSignU
