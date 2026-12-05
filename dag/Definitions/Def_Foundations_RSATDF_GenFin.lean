import Definitions.Def_Foundations_RSATDF_GenGood
import SigabaNeoStd.Machines.Prog.FrameIO
import Definitions.Def_Foundations_RSATDF_MachAssembly

/-!
# The RSA key generator machine: the final arithmetic and the output

After the two scans (`fin c ℓ W ew fb`):

* `finA1`: if a scan failed (`FDP` or `FDQ` blank) `PR, QR := fb` (`ℓ` bits each);
  `MD := 2^{2ℓ}` and `X := PR` padded, both in `W` bits;
* `mul1`: `NN := X · QR mod MD = p q` (`mulModP`, scratch `23 … 38`);
* `finA2`: `X := p − 1` padded, `Y := q − 1` (low bits cleared: `p`, `q` are odd);
  `mul2`: `PHI := (p − 1)(q − 1)`;
* `finA3`: `A1 := e`, `A2 := PHI` (moved bit by bit, so that its static bound is exactly `W`);
  then `Q` on `(e, φ)` gives `DO = d` (`callQ`);
* `outP`: `OUT := encodeTuple [n in 2ℓ bits, n in 2ℓ bits ++ d in W bits]`.

`run_fin_out`: the output register at the end, for every final pair `(p, q)` of distinct good
primes.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

def rMD : Fin NM := 17
def rX : Fin NM := 18
def rY : Fin NM := 19
def rNN : Fin NM := 20
def rPHI : Fin NM := 21
def rN2 : Fin NM := 22

/-- The scratch registers of `mulModP` are blank. -/
def Blank23 (r : Regs) : Prop := ∀ j : Fin NM, 23 ≤ j.val → r j = []

theorem eq_low_false {j t : Fin NM} (hj : 23 ≤ j.val) (ht : t.val < 23) : (j = t) = False := by
  simp only [eq_iff_iff, iff_false]; intro e; rw [e] at hj; omega

theorem blank23_of {s s' : Regs} (h : Blank23 s) (h' : ∀ j : Fin NM, 23 ≤ j.val → s' j = s j) :
    Blank23 s' := fun j hj => (h' j hj).trans (h j hj)

theorem Blank23.update {r : Regs} (h : Blank23 r) {j : Fin NM} (hj : j.val < 23) (v : List Bool) :
    Blank23 (Function.update r j v) := fun i hi => by
  rw [Function.update_of_ne (fun e => by rw [e] at hi; omega)]; exact h i hi

/-- `mulModP` for `NN := X · QR mod MD`. -/
def uN : Fin 20 → Fin NM :=
  ![20, 18, 15, 17, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
/-- `mulModP` for `PHI := X · Y mod MD`. -/
def uF : Fin 20 → Fin NM :=
  ![21, 18, 19, 17, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]

theorem uN_inj : Function.Injective uN := by decide
theorem uF_inj : Function.Injective uF := by decide
theorem uN_sc : ∀ i : Fin 20, 4 ≤ i.val → 23 ≤ (uN i).val := by decide
theorem uF_sc : ∀ i : Fin 20, 4 ≤ i.val → 23 ≤ (uF i).val := by decide

/-- The fallback pair. -/
def setFb (ℓ : ℕ) (fb : ℕ × ℕ) : Prog NM :=
  .seq (.prim (.clear rPR)) (.seq (NumberKit.emitW rPR (toBits ℓ fb.1))
    (.seq (.prim (.clear rQR)) (NumberKit.emitW rQR (toBits ℓ fb.2))))

def finA1 (ℓ W : ℕ) (fb : ℕ × ℕ) : Prog NM :=
  .seq (.ifBlank rFDP (setFb ℓ fb) (.ifBlank rFDQ (setFb ℓ fb) (nop rC)))
    (.seq (.prim (.clear rMD)) (.seq (NumberKit.emitW rMD (toBits W (2 ^ (2 * ℓ))))
      (.seq (.prim (.clear rX)) (.seq (.prim (.copy rX rPR))
        (NumberKit.emitW rX (List.replicate (W - ℓ) false))))))

def mul1 : Prog NM := Prog.map uN ModArith.mulModP

def finA2 (ℓ W : ℕ) : Prog NM :=
  .seq (.prim (.clear rX)) (.seq (.prim (.copy rX rPR)) (.seq (.prim (.tail rX))
    (.seq (.prim (.cons rX false)) (.seq (NumberKit.emitW rX (List.replicate (W - ℓ) false))
      (.seq (.prim (.clear rY)) (.seq (.prim (.copy rY rQR)) (.seq (.prim (.tail rY))
        (.prim (.cons rY false)))))))))

def mul2 : Prog NM := Prog.map uF ModArith.mulModP

def finA3 (W : ℕ) (ew : List Bool) : Prog NM :=
  .seq (.prim (.clear rA1)) (.seq (NumberKit.emitW rA1 ew) (.seq (.prim (.clear rA2))
    (NumberKit.moveN rA2 rPHI W)))

def outP (ℓ W : ℕ) : Prog NM :=
  .seq (.prim (.copy rN2 rNN)) (.seq (NumberKit.frameMoveN rOUT rNN (2 * ℓ))
    (.seq (NumberKit.emitW rOUT [false]) (.seq (NumberKit.frameMoveN rOUT rN2 (2 * ℓ))
      (.seq (NumberKit.frameMoveN rOUT rDO W) (NumberKit.emitW rOUT [false])))))

namespace Cfg

variable (c : Cfg)

/-- The final part of the key generator. -/
def fin (ℓ W : ℕ) (ew : List Bool) (fb : ℕ × ℕ) : XProg c.K :=
  .seq (c.M (finA1 ℓ W fb)) (.seq (c.M mul1) (.seq (c.M (finA2 ℓ W)) (.seq (c.M mul2)
    (.seq (c.M (finA3 W ew)) (.seq (c.callQ rA1 rA2 rFQ rDO) (c.M (outP ℓ W)))))))

/-- The decryption exponent computed for a pair. -/
def dOf (W e : ℕ) (pq : ℕ × ℕ) : ℕ :=
  val (Prog.run c.Q (c.inQ (toBits W e) (toBits W ((pq.1 - 1) * (pq.2 - 1)))) c.oQ)

end Cfg

theorem low_clear {ℓ v : ℕ} (hℓ : 1 ≤ ℓ) : false :: (toBits ℓ v).tail = toBits ℓ (v - v % 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have e : v - v % 2 = 2 * (v / 2) := by have := Nat.div_add_mod v 2; omega
  rw [e]; simp [toBits, Nat.mul_div_cancel_left]

theorem odd_sub {v : ℕ} (h : v % 2 = 1) : v - v % 2 = v - 1 := by omega

/-- **The output of the final part.** -/
theorem Cfg.run_fin_out (c : Cfg) {ℓ W e p q : ℕ} (fb : ℕ × ℕ) (hs : c.Spec ℓ W) (hℓ : 3 ≤ ℓ)
    (h2W : 2 * ℓ + 1 ≤ W) (he : e < 2 ^ W) (r : Regs) (hB : Blank23 r) (hO : r rOUT = [])
    (hpq : (p, q) ∈ RSA.primePairs ℓ e)
    (hfb : r rFDP = [] ∨ r rFDQ = [] → (p, q) = fb)
    (hok : ¬ (r rFDP = [] ∨ r rFDQ = []) → r rPR = toBits ℓ p ∧ r rQR = toBits ℓ q) :
    Prog.run (XProg.flat (c.fin ℓ W (toBits W e) fb)) (c.St r) (c.eM rOUT) =
      encodeTuple [toBits (2 * ℓ) (p * q),
        toBits (2 * ℓ) (p * q) ++ toBits W (c.dOf W e (p, q))] := by
  obtain ⟨hp, hq, hne, -, hpq2⟩ := MachAssembly.primePairs_facts hpq
  simp only at hp hq hne hpq2
  have hpg : p ∈ RSA.goodPrimes ℓ e := by
    simp only [RSA.primePairs, Finset.mem_filter, Finset.mem_product] at hpq; exact hpq.1.1
  have hqg : q ∈ RSA.goodPrimes ℓ e := by
    simp only [RSA.primePairs, Finset.mem_filter, Finset.mem_product] at hpq; exact hpq.1.2
  have bp := RSATDF.mem_goodPrimes hpg
  have bq := RSATDF.mem_goodPrimes hqg
  have h4 := two_pow_le hℓ
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hℓW : ℓ ≤ W := by omega
  have pw : 2 ^ ℓ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hℓW
  have p2W : 2 * 2 ^ (2 * ℓ) ≤ 2 ^ W := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- after the fallback
  set s1 := Prog.run (finA1 ℓ W fb) r with hs1
  have e1 : s1 rPR = toBits ℓ p ∧ s1 rQR = toBits ℓ q ∧
      s1 rMD = toBits W (2 ^ (2 * ℓ)) ∧ s1 rX = toBits W p ∧ s1 rOUT = [] ∧ Blank23 s1 := by
    have key : ∀ s : Regs, s rPR = toBits ℓ p → s rQR = toBits ℓ q → s rOUT = [] → Blank23 s →
        (∀ t : Fin NM, t ≠ rPR → t ≠ rQR → s t = r t) →
        Prog.run (.seq (.prim (.clear rMD)) (.seq (NumberKit.emitW rMD (toBits W (2 ^ (2 * ℓ))))
          (.seq (.prim (.clear rX)) (.seq (.prim (.copy rX rPR))
            (NumberKit.emitW rX (List.replicate (W - ℓ) false)))))) s = s1 →
        s1 rPR = toBits ℓ p ∧ s1 rQR = toBits ℓ q ∧
          s1 rMD = toBits W (2 ^ (2 * ℓ)) ∧ s1 rX = toBits W p ∧ s1 rOUT = [] ∧ Blank23 s1 := by
      intro s h1 h2 h3 h4' _ hr
      rw [← hr]
      simp only [run_seq, run_prim, NumberKit.run_emitW, Prim.apply]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp (config := { decide := true }) [Function.update_apply, h1]
      · simp (config := { decide := true }) [Function.update_apply, h2]
      · simp (config := { decide := true }) [Function.update_apply]
      · simp (config := { decide := true }) [Function.update_apply, h1]
        exact toBits_pad hℓW (by omega)
      · simp (config := { decide := true }) [Function.update_apply, h3]
      · exact blank23_of h4' (fun j hj => by
          simp (config := { decide := true }) [Function.update_apply, eq_low_false hj])
    by_cases hf : r rFDP = [] ∨ r rFDQ = []
    · have hpq' := hfb hf
      have hsf : ∀ s, Prog.run (setFb ℓ fb) s = Function.update (Function.update s rPR
          (toBits ℓ fb.1)) rQR (toBits ℓ fb.2) := by
        intro s
        simp only [setFb, run_seq, run_prim, NumberKit.run_emitW, Prim.apply]
        funext t
        by_cases h1 : t = rQR
        · subst h1; simp (config := { decide := true }) [Function.update_apply]
        · by_cases h2 : t = rPR
          · subst h2; simp (config := { decide := true }) [Function.update_apply]
          · simp [Function.update_apply, h1, h2]
      have hA : Prog.run (.ifBlank rFDP (setFb ℓ fb) (.ifBlank rFDQ (setFb ℓ fb) (nop rC))) r =
          Function.update (Function.update r rPR (toBits ℓ p)) rQR (toBits ℓ q) := by
        rw [run_ifBlank]
        rcases hf with h | h
        · rw [if_pos h, hsf, ← hpq']
        · by_cases h' : r rFDP = []
          · rw [if_pos h', hsf, ← hpq']
          · rw [if_neg h', run_ifBlank, if_pos h, hsf, ← hpq']
      refine key (Function.update (Function.update r rPR (toBits ℓ p)) rQR (toBits ℓ q))
        (by simp (config := { decide := true }) [Function.update_apply])
        (by simp) (by simp (config := { decide := true }) [Function.update_apply, hO])
        (blank23_of hB (fun j hj => by
          simp (config := { decide := true }) [Function.update_apply, eq_low_false hj]))
        (fun t h1 h2 => by simp [h1, h2]) ?_
      rw [hs1, finA1, run_seq (Prog.ifBlank rFDP (setFb ℓ fb) (Prog.ifBlank rFDQ (setFb ℓ fb)
        (nop rC))), hA]
    · obtain ⟨h1, h2⟩ := hok hf
      have hA : Prog.run (.ifBlank rFDP (setFb ℓ fb) (.ifBlank rFDQ (setFb ℓ fb) (nop rC))) r =
          r := by
        rw [run_ifBlank, if_neg (fun h => hf (Or.inl h)), run_ifBlank,
          if_neg (fun h => hf (Or.inr h)), run_nop]
      exact key r h1 h2 hO hB (fun _ _ _ => rfl) (by
        rw [hs1, finA1, run_seq (Prog.ifBlank rFDP (setFb ℓ fb) (Prog.ifBlank rFDQ (setFb ℓ fb)
          (nop rC))), hA])
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := e1
  -- `NN := p q`
  have hmd : val (toBits W (2 ^ (2 * ℓ))) = 2 ^ (2 * ℓ) := by
    rw [val_toBits, Nat.mod_eq_of_lt (by omega)]
  have hp2 : p < 2 ^ (2 * ℓ) :=
    lt_of_lt_of_le bp.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hq2 : q < 2 ^ (2 * ℓ) :=
    lt_of_lt_of_le bq.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  set s2 := Prog.run mul1 s1 with hs2
  have e2 : s2 = Function.update s1 rNN (toBits W (p * q)) := by
    rw [hs2, mul1, ModArith.run_map_mulModP uN_inj s1 (fun i hi => f6 _ (uN_sc i hi))
      (by show (s1 rX).length = (s1 rMD).length; rw [f4, f3]; simp)
      (by show s1 rMD ≠ []; rw [f3]; intro h; have := congrArg List.length h; simp at this; omega)
      (by show val (s1 rX) < val (s1 rMD); rw [f4, f3, hmd, val_toBits, Nat.mod_eq_of_lt (by omega)]
          exact hp2)
      (by show 2 * val (s1 rMD) ≤ 2 ^ (s1 rMD).length; rw [f3, hmd, length_toBits]; exact p2W)]
    show Function.update s1 rNN (ModArith.mulModW (s1 rMD) (s1 rX) (s1 rQR)) = _
    rw [ModArith.mulModW, f3, f4, f2, hmd, length_toBits, val_toBits, val_toBits,
      Nat.mod_eq_of_lt (by omega : p < 2 ^ W), Nat.mod_eq_of_lt bq.2, Nat.mod_eq_of_lt hpq2]
  -- `PHI := (p − 1)(q − 1)`
  set s3 := Prog.run (finA2 ℓ W) s2 with hs3
  have g1 : s3 rX = toBits W (p - 1) ∧ s3 rY = toBits ℓ (q - 1) ∧ s3 rMD = s1 rMD ∧
      s3 rNN = toBits W (p * q) ∧ s3 rOUT = [] ∧ Blank23 s3 := by
    rw [hs3, e2]
    simp only [finA2, run_seq, run_prim, NumberKit.run_emitW, Prim.apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (config := { decide := true }) [Function.update_apply, f1]
      rw [← odd_sub hpo, ← a2w_eq (by omega) hℓW bp.2]; rfl
    · simp (config := { decide := true }) [Function.update_apply, f2]
      rw [← odd_sub hqo, low_clear (by omega)]
    · simp (config := { decide := true }) [Function.update_apply]
    · simp (config := { decide := true }) [Function.update_apply]
    · simp (config := { decide := true }) [Function.update_apply, f5]
    · exact blank23_of f6 (fun j hj => by
        simp (config := { decide := true }) [Function.update_apply, eq_low_false hj])
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g1
  have hφ : (p - 1) * (q - 1) < 2 ^ (2 * ℓ) := by
    calc (p - 1) * (q - 1) ≤ p * q := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ < 2 ^ (2 * ℓ) := hpq2
  set s4 := Prog.run mul2 s3 with hs4
  have e4 : s4 = Function.update s3 rPHI (toBits W ((p - 1) * (q - 1))) := by
    rw [hs4, mul2, ModArith.run_map_mulModP uF_inj s3 (fun i hi => g6 _ (uF_sc i hi))
      (by show (s3 rX).length = (s3 rMD).length; rw [g1, g3, f3]; simp)
      (by show s3 rMD ≠ []; rw [g3, f3]; intro h; have := congrArg List.length h; simp at this
          omega)
      (by show val (s3 rX) < val (s3 rMD)
          rw [g1, g3, f3, hmd, val_toBits, Nat.mod_eq_of_lt (by omega)]; omega)
      (by show 2 * val (s3 rMD) ≤ 2 ^ (s3 rMD).length; rw [g3, f3, hmd, length_toBits]; exact p2W)]
    show Function.update s3 rPHI (ModArith.mulModW (s3 rMD) (s3 rX) (s3 rY)) = _
    rw [ModArith.mulModW, g3, f3, g1, g2, hmd, length_toBits, val_toBits, val_toBits,
      Nat.mod_eq_of_lt (by omega : p - 1 < 2 ^ W), Nat.mod_eq_of_lt (by omega : q - 1 < 2 ^ ℓ),
      Nat.mod_eq_of_lt hφ]
  -- `A1 := e`, `A2 := φ`
  set s5 := Prog.run (finA3 W (toBits W e)) s4 with hs5
  have k1 : s5 rA1 = toBits W e ∧ s5 rA2 = toBits W ((p - 1) * (q - 1)) ∧
      s5 rNN = toBits W (p * q) ∧ s5 rOUT = [] := by
    rw [hs5, e4]
    simp only [finA3, run_seq, run_prim, NumberKit.run_emitW, Prim.apply]
    rw [NumberKit.run_moveN (by decide)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp (config := { decide := true }) [Function.update_apply]
    · simp (config := { decide := true }) [Function.update_apply]
    · simp (config := { decide := true }) [Function.update_apply, g4]
    · simp (config := { decide := true }) [Function.update_apply, g5]
  obtain ⟨k1, k2, k3, k4⟩ := k1
  -- the call of `Q` and the output
  have hφ1 : 1 < (p - 1) * (q - 1) := by
    have : 3 * 3 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcop : Nat.Coprime e ((p - 1) * (q - 1)) := by
    have c1 := (Finset.mem_filter.mp hpg).2.2
    have c2 := (Finset.mem_filter.mp hqg).2.2
    exact Nat.Coprime.mul_right c1 c2
  obtain ⟨-, hQ⟩ := hs.runQ e ((p - 1) * (q - 1)) he (by omega) hφ1
  obtain ⟨hlen, -⟩ := hQ hcop
  set dw := Prog.run c.Q (c.inQ (toBits W e) (toBits W ((p - 1) * (q - 1)))) c.oQ with hdw
  have hdw' : dw = toBits W (c.dOf W e (p, q)) := by
    rw [Cfg.dOf, ← hdw, ← hlen, toBits_val]
  show Prog.run (XProg.flat (c.M (outP ℓ W))) (Prog.run (XProg.flat (c.callQ rA1 rA2 rFQ rDO))
    (Prog.run (XProg.flat (c.M (finA3 W (toBits W e)))) (Prog.run (XProg.flat (c.M mul2))
      (Prog.run (XProg.flat (c.M (finA2 ℓ W))) (Prog.run (XProg.flat (c.M mul1))
        (Prog.run (XProg.flat (c.M (finA1 ℓ W fb))) (c.St r))))))) (c.eM rOUT) = _
  rw [c.run_M, c.run_M, c.run_M, c.run_M, c.run_M, c.run_callQ, c.run_M, Cfg.St_eM, ← hs1,
    ← hs2, ← hs3, ← hs4, ← hs5, k1, k2, ← hdw]
  set s6 := Function.update (Function.update s5 rFQ (Prog.run c.Q (c.inQ (toBits W e)
    (toBits W ((p - 1) * (q - 1)))) c.f)) rDO dw with hs6
  have m1 : s6 rNN = toBits W (p * q) := by
    rw [hs6]; simp (config := { decide := true }) [Function.update_apply, k3]
  have m2 : s6 rOUT = [] := by
    rw [hs6]; simp (config := { decide := true }) [Function.update_apply, k4]
  have m3 : s6 rDO = dw := by rw [hs6]; simp
  have hlW : 2 * ℓ ≤ W := by omega
  simp only [outP, run_seq, run_prim, Prim.apply]
  simp only [NumberKit.run_emitW]
  rw [NumberKit.run_frameMoveN (o := rOUT) (x := rNN) (by decide) (2 * ℓ) _ ?g1]
  rw [NumberKit.run_frameMoveN (o := rOUT) (x := rN2) (by decide) (2 * ℓ) _ ?g2]
  rw [NumberKit.run_frameMoveN (o := rOUT) (x := rDO) (by decide) W _ ?g3]
  case g1 => simp (config := { decide := true }) [Function.update_apply, m1, length_toBits]; omega
  case g2 => simp (config := { decide := true }) [Function.update_apply, m1, length_toBits]; omega
  case g3 => simp (config := { decide := true }) [Function.update_apply, m3, hlen]
  simp (config := { decide := true }) [Function.update_apply, m1, m2, m3]
  rw [ModArith.take_toBits _ _ _ hlW, hdw', ModArith.take_toBits _ _ _ le_rfl,
    Prog.encodeTuple_cons, Prog.encodeTuple_cons, Prog.encodeTuple_nil, NumberKit.frame_eq,
    NumberKit.frame_eq, NumberKit.frameBody, NumberKit.frameBody, NumberKit.frameBody]
  simp [List.flatMap_append]
