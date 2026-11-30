import Definitions.Def_Foundations_HashSign_HCost

/-!
# Hash-and-sign (Theorem 13.1): the collision finder `B_H` from three closed machines

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). `hReduction_of_specs`: from the three
specifications of `Def_Foundations_HashSign_HKits` (the closed handler machines `HandlerSpec`, the
preparation `PreSpec`, the post-processing `PostSpec`, each of cost polynomial in
`cost s + cost hI` and the capacity or input bound), the statement of the theorem node
`Foundations.HashSign.hReduction_exists_polyE`: for every `s`, `hI`, `A` a collision finder
`B_H = Pre ⨟ (Inl ⨟ Post)` with `HReductionLaw` (`hReductionLaw_machBH`, capacity
`N = A.time + 1`) and `cost B_H ≤ K · (cost s + cost hI)^D · (cost A)^D`, `K` and `D` depending only
on the parameters and the specification constants (the bounds of `Def_Foundations_HashSign_HCost`
on the base `Z = 3 (cost s + cost hI) cost A`).
-/

set_option linter.unusedSectionVars false

namespace Foundations.HashSignH

open SigabaNeo SigabaNeo.Inline Cslib Foundations.HashSign

/-- **Theorem 13.1's collision finder from the three closed machines.** -/
theorem hReduction_of_specs (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
    {c₁ d₁ c₂ d₂ c₃ d₃ : ℕ} (hH : HandlerSpec secBits pS pH c₁ d₁) (hP : PreSpec pS pH c₂ d₂)
    (hQ : PostSpec pH c₃ d₃) :
    ∃ K d e : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1), ∃ B : Machine,
      HReductionLaw secBits pS pH s hI A B ∧
        B.cost ≤ K * (Signature.cost s + CRHash.cost hI) ^ d * A.cost ^ e := by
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
  refine ⟨Kt * 3 ^ Dt, Dt, Dt, fun s hI A => ?_⟩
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

end Foundations.HashSignH
