import Definitions.Def_Foundations_RSATDF_GenDesc

/-!
# The RSA key generator machine: `GSpec`

`gSpec`: from a primality program (`RSATDF.PrimalityProg`, constants `C₁`, `d₁`) and a
modular-inverse program (`RSATDF.InvModProg`, constants `C₂`, `d₂`), the key generator machine
`Cfg.mach` (at `ℓ = primeBits`, width `W = dWidth rp`, `ew = e` in `W` bits) meets
`MachSpecs.GSpec`:

* law: `Cfg.run_mach`; trapdoor: `Cfg.dOf_spec`;
* cost: with `X = ℓ + T + secBits + size e + 1` and `D = d₁ + d₂ + 2`, every atom is below
  `X ^ D` (`atoms_le`), the clock parameter `Ydef` and the state count plus `5` are at most
  `A · X ^ D` with `A = 40000 + 200 (C₁ + C₂) + 3 · 2^{d₂} C₂`, and with `KK = 39 + C₁ + C₂`
  (`final_bound`)
  `time + descLen ≤ (40000 A³ + 6 · 3^KK (4 + 4 KK + A) A) · X ^ (3 D)`.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog MachCommon RSA

/-- The polynomial atoms of the key generator below `X ^ D`. -/
theorem atoms_le {ℓ T W X D d₁ d₂ C₁ C₂ tP lP sP tQ lQ sQ : ℕ} (hX : 1 ≤ X) (hℓ : ℓ + 1 ≤ X)
    (hT : T ≤ X) (hW : W + 1 ≤ 2 * X) (hD : d₁ + d₂ + 2 ≤ D)
    (hP : tP + lP + sP ≤ C₁ * (ℓ + 1) ^ d₁) (hQ : tQ + lQ + sQ ≤ C₂ * (W + 1) ^ d₂) :
    1 ≤ X ^ D ∧ X ≤ X ^ D ∧ ℓ * T ≤ X ^ D ∧ tP + lP + sP ≤ C₁ * X ^ D ∧
      tQ + lQ + sQ ≤ (2 ^ d₂ * C₂) * X ^ D := by
  have h1 : X ≤ X ^ D := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ D := Nat.pow_le_pow_right hX (by omega)
  have h2 : X * X ≤ X ^ D := by
    calc X * X = X ^ 2 := (sq X).symm
      _ ≤ X ^ D := Nat.pow_le_pow_right hX (by omega)
  refine ⟨Nat.one_le_pow _ _ hX, h1, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul (by omega) hT).trans h2
  · calc tP + lP + sP ≤ C₁ * (ℓ + 1) ^ d₁ := hP
      _ ≤ C₁ * X ^ d₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓ _)
      _ ≤ C₁ * X ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by omega))
  · calc tQ + lQ + sQ ≤ C₂ * (W + 1) ^ d₂ := hQ
      _ ≤ C₂ * (2 * X) ^ d₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (2 ^ d₂ * C₂) * X ^ d₂ := by rw [mul_pow]; ring
      _ ≤ (2 ^ d₂ * C₂) * X ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by omega))

/-- **The machine of `G`**, from a primality program and a modular-inverse program. -/
theorem gSpec : RSATDF.PrimalityProg → RSATDF.InvModProg → MachSpecs.GSpec := by
  rintro ⟨C₁, d₁, hP⟩ ⟨C₂, d₂, hQ⟩
  refine ⟨40000 * (40000 + 200 * (C₁ + C₂) + 3 * (2 ^ d₂ * C₂)) ^ 3 +
      6 * 3 ^ (39 + C₁ + C₂) * (4 + 4 * (39 + C₁ + C₂) + (40000 + 200 * (C₁ + C₂) +
        3 * (2 ^ d₂ * C₂))) * (40000 + 200 * (C₁ + C₂) + 3 * (2 ^ d₂ * C₂)),
    3 * (d₁ + d₂ + 2), ?_⟩
  intro tp rp T fb hfb hadm
  obtain ⟨hℓ3, h2W, he⟩ := width_facts rp hadm
  obtain ⟨kP, P, i0, o, hkP, wfP, cfP, runP, bP⟩ := hP rp.primeBits
  obtain ⟨kQ, Q, i1, i2, f, oQ, hkQ, -, wfQ, cfQ, runQ, bQ⟩ := hQ (dWidth rp)
  let c : Cfg := ⟨kP, P, i0, o, kQ, Q, i1, i2, f, oQ⟩
  have hs : c.Spec rp.primeBits (dWidth rp) := ⟨wfP, cfP, wfQ, cfQ, runP, runQ⟩
  refine ⟨c.mach rp.primeBits (dWidth rp) T (toBits (dWidth rp) rp.e) fb, c.dOf (dWidth rp) rp.e,
    ?_, fun pq hpq => c.dOf_spec rp hadm hs pq hpq, c.run_mach rp T fb hadm hs hfb _⟩
  have hew : (toBits (dWidth rp) rp.e).length = dWidth rp := length_toBits _ _
  have ht := c.time_le_Y (ℓ := rp.primeBits) (W := dWidth rp) (T := T) (toBits (dWidth rp) rp.e) fb (by omega) (by omega) hew
    (c.yok_Ydef _ _ _ _ _)
  have hdl : (c.mach rp.primeBits (dWidth rp) T (toBits (dWidth rp) rp.e) fb).descLen ≤ _ :=
    descLen_le _ _ _
  have hY := c.Ydef_le (ℓ := rp.primeBits) (T := T) (toBits (dWidth rp) rp.e) fb hew
  have hS := c.size_gProg rp.primeBits (dWidth rp) T (toBits (dWidth rp) rp.e) fb
  rw [hew, pc_eq] at hS
  have hWd : dWidth rp = 2 * rp.primeBits + rp.e.size := rfl
  have bP' : Prog.timeBound c.P rp.primeBits + Prog.lenBound c.P rp.primeBits + c.P.size ≤
      C₁ * (rp.primeBits + 1) ^ d₁ := bP
  have bQ' : Prog.timeBound c.Q (dWidth rp) + Prog.lenBound c.Q (dWidth rp) + c.Q.size ≤
      C₂ * (dWidth rp + 1) ^ d₂ := bQ
  have hkP' : c.kP ≤ C₁ := hkP
  have hkQ' : c.kQ ≤ C₂ := hkQ
  clear bP bQ runP runQ
  obtain ⟨a1, a2, a3, a4, a5⟩ := atoms_le (ℓ := rp.primeBits) (T := T) (W := dWidth rp)
    (X := rp.primeBits + T + tp.secBits + rp.e.size + 1)
    (D := d₁ + d₂ + 2) (by omega) (by omega) (by omega) (by omega) (by omega) bP' bQ'
  have hm : (rp.primeBits - 1) * T ≤ rp.primeBits * T := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hK : c.K ≤ 39 + C₁ + C₂ := by show 39 + c.kP + c.kQ ≤ _; omega
  refine final_bound (by omega) ?_ ?_ hK ht hdl
  all_goals
    generalize (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ (d₁ + d₂ + 2) = Z at *
    have e : (40000 + 200 * (C₁ + C₂) + 3 * (2 ^ d₂ * C₂)) * Z =
        40000 * Z + 200 * (C₁ * Z) + 200 * (C₂ * Z) + 3 * ((2 ^ d₂ * C₂) * Z) := by ring
    rw [e]
    have f1 : C₁ ≤ C₁ * Z := Nat.le_mul_of_pos_right _ a1
    have f2 : C₂ ≤ C₂ * Z := Nat.le_mul_of_pos_right _ a1
    generalize C₁ * Z = P1 at *
    generalize C₂ * Z = P2 at *
    generalize (2 ^ d₂ * C₂) * Z = P3 at *
    generalize Prog.timeBound c.P rp.primeBits = TP at *
    generalize Prog.timeBound c.Q (dWidth rp) = TQ at *
    generalize Prog.lenBound c.P rp.primeBits = LP at *
    generalize Prog.lenBound c.Q (dWidth rp) = LQ at *
    generalize rp.primeBits * T = n at *
    generalize (rp.primeBits - 1) * T = m at *
    omega

end Foundations.RSATDF.Gen
