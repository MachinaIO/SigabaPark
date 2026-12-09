import Definitions.Def_Foundations_RSATDF_GenPoly

/-!
# The RSA key generator machine: state count, description length and the clock parameter

* `pcount_finA1`, `pcount_finA2`, `pcount_finA3`, `pcount_outP`, `pc_eq`: primitive counts of the
  loop-free pieces of the key generator (linear in `ℓ`, `W`; the coins `6 (ℓ − 1) T + 1`).
* `size_callP`, `size_callQ`, `size_body`, `size_fin`, `size_gProg`: the state count of the
  key generator program is at most `2 |P| + 3 |Q| + 180 (kP + kQ) + 60 · pc + 120 T +
  60 (20 ℓ + 3 |ew| + 10 W) + 27000` (`|P|`, `|Q|` the state counts of the called programs).
* `Ydef`, `yok_Ydef`, `Ydef_le`: an explicit clock parameter `Y` satisfying `Yok`, linear in the
  atoms `W`, `T`, `ℓ T`, the time and length bounds of `P` and `Q`, and their tape counts.
* `descLen_le`: the description length of a bounded loader machine (`0` kept input bits) is at most
  `6 S 3^k (4 + 4k + S)` with `S = size + 5`.
* `final_bound`: pure arithmetic combining `time ≤ 40000 Y^3` and that description bound into
  one polynomial bound `C · X^(3D)` once `Y` and `S` are at most `A · X^D`.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

theorem pcount_finA1 (ℓ W : ℕ) (fb : ℕ × ℕ) : pcount (finA1 ℓ W fb) ≤ 4 * ℓ + 2 * W + 20 := by
  simp only [finA1, setFb, pcount, Foundations.DHM.pcount_emitW, length_toBits,
    List.length_replicate, nop]
  omega

theorem pcount_finA2 (ℓ W : ℕ) : pcount (finA2 ℓ W) ≤ W + 12 := by
  simp only [finA2, pcount, Foundations.DHM.pcount_emitW, List.length_replicate]
  omega

theorem pcount_finA3 (W : ℕ) (ew : List Bool) : pcount (finA3 W ew) = ew.length + 2 * W + 4 := by
  simp only [finA3, pcount, Foundations.DHM.pcount_emitW, pcount_moveN']
  omega

theorem pcount_outP (ℓ W : ℕ) : pcount (outP ℓ W) ≤ 12 * ℓ + 3 * W + 8 := by
  simp only [outP, pcount, Foundations.DHM.pcount_emitW, Foundations.DHM.pcount_frameMoveN,
    List.length_cons, List.length_nil]
  omega

theorem pc_eq (ℓ T : ℕ) : Cfg.pc ℓ T = 6 * ((ℓ - 1) * T) + 1 := by
  unfold Cfg.pc; rw [Foundations.DHM.pcount_coinsP]; ring

namespace Cfg
variable (c : Cfg)

theorem size_M (p : Prog NM) : (c.M p).size = p.size := rfl

theorem size_M_lf (p : Prog NM) (hp : p.LoopFree) : (c.M p).size ≤ 60 * pcount p :=
  Foundations.DHM.size_le_of_loopFree hp

theorem size_callP (src flag : Fin NM) : (c.callP src flag).size ≤ c.P.size + 60 * (c.kP + 3) := by
  simp only [callP, XProg.size_seq, XProg.size_prog, XProg.size_frame]
  have h1 := Foundations.DHM.size_le_of_loopFree (p := (Prog.prim (Prim.copy (c.eP c.i0) (c.eM src))))
    trivial
  have h2 := Foundations.DHM.size_le_of_loopFree
    (p := Prog.seq (.prim (.copy (c.eM flag) (c.eP c.o))) (clears (c.eM 0) (List.ofFn c.eP)))
    ⟨trivial, lf_clears _ _⟩
  simp only [pcount, pcount_clears, List.length_ofFn] at h1 h2
  omega

theorem size_callQ (a1 a2 flag out : Fin NM) :
    (c.callQ a1 a2 flag out).size ≤ c.Q.size + 60 * (c.kQ + 5) := by
  simp only [callQ, XProg.size_seq, XProg.size_prog, XProg.size_frame]
  have h1 := Foundations.DHM.size_le_of_loopFree
    (p := Prog.seq (.prim (.copy (c.eQ c.i1) (c.eM a1))) (.prim (.copy (c.eQ c.i2) (c.eM a2))))
    ⟨trivial, trivial⟩
  have h2 := Foundations.DHM.size_le_of_loopFree
    (p := Prog.seq (.prim (.copy (c.eM flag) (c.eQ c.f)))
        (.seq (.prim (.copy (c.eM out) (c.eQ c.oQ))) (clears (c.eM 0) (List.ofFn c.eQ))))
    ⟨trivial, trivial, lf_clears _ _⟩
  simp only [pcount, pcount_clears, List.length_ofFn] at h1 h2
  omega


theorem size_body (ℓ W : ℕ) (ew : List Bool) (FD RES CMP : Fin NM) :
    (c.body ℓ W ew FD RES CMP).size ≤
      c.P.size + c.Q.size + 60 * (c.kP + c.kQ) + 60 * (2 * ℓ + ew.length + W) + 2400 := by
  simp only [body, buildC, XProg.size_seq, size_M]
  have h1 := Foundations.DHM.size_le_of_loopFree (p := buildC (ℓ - 1)) ⟨trivial, lf_chunk _⟩
  have h2 := Foundations.DHM.size_le_of_loopFree (lf_buildA ℓ W ew)
  have h3 := Foundations.DHM.size_le_of_loopFree (lf_post FD RES CMP)
  have h4 := c.size_callP rC rFP
  have h5 := c.size_callQ rA1 rA2 rFQ rDO
  simp only [buildC, pcount, pcount_chunk, pcount_buildA, pcount_post] at h1 h2 h3
  omega

theorem size_fin (ℓ W : ℕ) (ew : List Bool) (fb : ℕ × ℕ) :
    (c.fin ℓ W ew fb).size ≤ c.Q.size + 60 * c.kQ + 60 * (16 * ℓ + ew.length + 8 * W) + 21000 := by
  simp only [fin, XProg.size_seq, size_M, mul1, mul2, Prog.size_map,
    (ModArith.bounds_mulModP 0).2.2]
  have h1 := Foundations.DHM.size_le_of_loopFree (lf_finA1 ℓ W fb)
  have h2 := Foundations.DHM.size_le_of_loopFree (lf_finA2 ℓ W)
  have h3 := Foundations.DHM.size_le_of_loopFree (lf_finA3 W ew)
  have h4 := Foundations.DHM.size_le_of_loopFree (lf_outP ℓ W)
  have h5 := c.size_callQ rA1 rA2 rFQ rDO
  have := pcount_finA1 ℓ W fb
  have := pcount_finA2 ℓ W
  have := pcount_finA3 W ew
  have := pcount_outP ℓ W
  omega

/-- **The state count of the key generator.** -/
theorem size_gProg (ℓ W T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) :
    (c.gProg ℓ W T ew fb).size ≤ 2 * c.P.size + 3 * c.Q.size + 120 * (c.kP + c.kQ) +
      60 * c.kQ + 60 * pc ℓ T + 120 * T + 60 * (20 * ℓ + 3 * ew.length + 10 * W) + 27000 := by
  simp only [gProg, rest, scan, XProg.size_seq, XProg.size_loop, size_M]
  have h1 := Foundations.DHM.size_le_of_loopFree (Foundations.DHM.lf_coinsP (k := NM) rR rH
    (2 * ((ℓ - 1) * T)))
  have h2 := Foundations.DHM.size_le_of_loopFree (lf_initCT T)
  rw [pcount_initCT] at h2
  have h3 := c.size_body ℓ W ew rFDP rPR rZB
  have h4 := c.size_body ℓ W ew rFDQ rQR rPR
  have h5 := c.size_fin ℓ W ew fb
  unfold pc
  omega

/-- The clock parameter of the key generator. -/
def Ydef (ℓ W T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) : ℕ :=
  20 + 2 * ℓ + (2 * W + 7) + Prog.timeBound c.P ℓ + Prog.timeBound c.Q W + (c.kP + 2) +
    (c.Bend ℓ W T fb + pcount (finA3 W ew) + c.kQ + 3)

theorem yok_Ydef (ℓ W T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) :
    c.Yok ℓ W T fb ew (c.Ydef ℓ W T ew fb) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Ydef <;> omega

theorem Ydef_le {ℓ W T : ℕ} (ew : List Bool) (fb : ℕ × ℕ) (hew : ew.length = W) :
    c.Ydef ℓ W T ew fb ≤ 200 * (W + T + 1) + 6 * (ℓ * T) + Prog.timeBound c.P ℓ +
      Prog.timeBound c.Q W + Prog.lenBound c.P ℓ + Prog.lenBound c.Q W + c.kP + c.kQ + 50 * ℓ := by
  unfold Ydef Bend B2 B1 Bs
  rw [pc_eq]
  have h1 := pcount_finA1 ℓ W fb
  have h2 := pcount_finA2 ℓ W
  have h3 := pcount_finA3 W ew
  have h4 := pcount_outP ℓ W
  have h5 : (ℓ - 1) * T ≤ ℓ * T := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  generalize Prog.timeBound c.P ℓ = TP
  generalize Prog.timeBound c.Q W = TQ
  generalize Prog.lenBound c.P ℓ = LP
  generalize Prog.lenBound c.Q W = LQ
  generalize (ℓ - 1) * T = m at *
  generalize ℓ * T = n at *
  omega

end Cfg

theorem descLen_le {k : ℕ} (p : XProg k) (i₀ o : Fin k) :
    (XProg.toMachineB p i₀ o 0).descLen ≤
      6 * (p.size + 5) * 3 ^ k * (4 + 4 * k + (p.size + 5)) := by
  rw [XProg.descLen_toMachineB, XProg.card_state]
  have hs : Nat.size (p.size + (0 + 3) + 2) ≤ p.size + 5 :=
    Nat.size_le.mpr (by have := Nat.lt_two_pow_self (n := p.size + 5); simpa using this)
  have he : Machine.entryBits k (p.size + (0 + 3) + 2) 0 ≤ 4 + 4 * k + (p.size + 5) := by
    unfold Machine.entryBits; simp only [Nat.size_zero]; omega
  have e5 : p.size + (0 + 3) + 2 = p.size + 5 := by ring
  rw [e5] at he ⊢
  rw [pow_zero, mul_one]
  exact Nat.mul_le_mul_left _ he

theorem final_bound {X Y S A K KK D t dl : ℕ} (hX : 1 ≤ X) (hY : Y ≤ A * X ^ D)
    (hS : S ≤ A * X ^ D) (hK : K ≤ KK) (ht : t ≤ 40000 * Y ^ 3)
    (hdl : dl ≤ 6 * S * 3 ^ K * (4 + 4 * K + S)) :
    t + dl ≤ (40000 * A ^ 3 + 6 * 3 ^ KK * (4 + 4 * KK + A) * A) * X ^ (3 * D) := by
  have hZ : 1 ≤ X ^ D := Nat.one_le_pow _ _ hX
  have e3 : X ^ (3 * D) = (X ^ D) ^ 3 := by rw [Nat.mul_comm, pow_mul]
  rw [e3]
  generalize X ^ D = Z at *
  have a1 : t ≤ 40000 * A ^ 3 * Z ^ 3 := by
    calc t ≤ 40000 * Y ^ 3 := ht
      _ ≤ 40000 * (A * Z) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY 3)
      _ = 40000 * A ^ 3 * Z ^ 3 := by ring
  have hK3 : 3 ^ K ≤ 3 ^ KK := Nat.pow_le_pow_right (by norm_num) hK
  have b1 : 4 + 4 * K + S ≤ (4 + 4 * KK + A) * Z := by
    have : (4 + 4 * KK + A) * Z = (4 + 4 * KK) * Z + A * Z := by ring
    have : 4 + 4 * KK ≤ (4 + 4 * KK) * Z := Nat.le_mul_of_pos_right _ hZ
    omega
  have hZ2 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have a2 : dl ≤ 6 * 3 ^ KK * (4 + 4 * KK + A) * A * Z ^ 3 := by
    calc dl ≤ 6 * S * 3 ^ K * (4 + 4 * K + S) := hdl
      _ ≤ 6 * (A * Z) * 3 ^ KK * ((4 + 4 * KK + A) * Z) := by
          gcongr
      _ = 6 * 3 ^ KK * (4 + 4 * KK + A) * A * Z ^ 2 := by ring
      _ ≤ 6 * 3 ^ KK * (4 + 4 * KK + A) * A * Z ^ 3 := Nat.mul_le_mul_left _ hZ2
  have e : (40000 * A ^ 3 + 6 * 3 ^ KK * (4 + 4 * KK + A) * A) * Z ^ 3 =
      40000 * A ^ 3 * Z ^ 3 + 6 * 3 ^ KK * (4 + 4 * KK + A) * A * Z ^ 3 := by ring
  rw [e]
  exact Nat.add_le_add a1 a2

end Foundations.RSATDF.Gen
