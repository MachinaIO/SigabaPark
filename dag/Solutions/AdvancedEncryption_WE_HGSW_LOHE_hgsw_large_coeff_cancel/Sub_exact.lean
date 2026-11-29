import Mathlib
import Definitions.Def_WE_HGSW_LOHE

open AdvancedEncryption.WE.HGSWLOHE

theorem solution
    (q N m L Be : ℕ)
    (A : Fin N → Matrix (Fin L) (Fin m) (ZMod q))
    (s : Fin m → ZMod q)
    (e : Fin N → Fin L → ℤ)
    (x w : Fin N → ZMod q)
    (bits : Fin N → Fin L → ℤ)
    (hbits : ∀ i : Fin N, isBitDecomp (w i) (bits i))
    (he : ∀ (i : Fin N) (k : Fin L), (e i k).natAbs ≤ Be)
    (hzero : ∑ i : Fin N, w i * x i = 0) :
    (∑ i : Fin N, hgswScalarEval (bits i) (hgswEnc (A i) s (e i) (x i)) =
      (∑ i : Fin N, ∑ k : Fin L, (bits i k : ZMod q) * ((A i).mulVec s k)) +
        ((∑ i : Fin N, hgswNoiseEval (bits i) (e i) : ℤ) : ZMod q)) ∧
    (∑ i : Fin N, hgswNoiseEval (bits i) (e i)).natAbs ≤ N * L * Be := by
  constructor
  · have hi : ∀ i : Fin N,
        hgswScalarEval (bits i) (hgswEnc (A i) s (e i) (x i)) =
          (∑ k : Fin L, (bits i k : ZMod q) * ((A i).mulVec s k)) +
            ((hgswNoiseEval (bits i) (e i) : ℤ) : ZMod q) + w i * x i := by
      intro i
      unfold hgswScalarEval hgswEnc hgswNoiseEval
      have hsplit :
          ∑ k : Fin L, (bits i k : ZMod q) *
            ((A i).mulVec s k + (e i k : ZMod q) + x i * gadgetVec q L k) =
          ∑ k : Fin L, (((bits i k : ZMod q) * ((A i).mulVec s k) +
            (bits i k : ZMod q) * (e i k : ZMod q)) +
            ((bits i k : ZMod q) * gadgetVec q L k) * x i) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, (hbits i).2]
      simp only [Int.cast_sum, Int.cast_mul]
    calc
      ∑ i : Fin N, hgswScalarEval (bits i) (hgswEnc (A i) s (e i) (x i))
          = ∑ i : Fin N, ((∑ k : Fin L, (bits i k : ZMod q) * ((A i).mulVec s k)) +
              ((hgswNoiseEval (bits i) (e i) : ℤ) : ZMod q) + w i * x i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact hi i
      _ = (∑ i : Fin N, ∑ k : Fin L, (bits i k : ZMod q) * ((A i).mulVec s k)) +
            (∑ i : Fin N, ((hgswNoiseEval (bits i) (e i) : ℤ) : ZMod q)) +
            (∑ i : Fin N, w i * x i) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i : Fin N, ∑ k : Fin L, (bits i k : ZMod q) * ((A i).mulVec s k)) +
            ((∑ i : Fin N, hgswNoiseEval (bits i) (e i) : ℤ) : ZMod q) := by
            rw [hzero, add_zero, Int.cast_sum]
  · have natAbs_sum_le : ∀ {n : ℕ} (t : Finset (Fin n)) (f : Fin n → ℤ),
        (∑ j ∈ t, f j).natAbs ≤ ∑ j ∈ t, (f j).natAbs := by
      intro n t f
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    have hnoise_i : ∀ i : Fin N, (hgswNoiseEval (bits i) (e i)).natAbs ≤ L * Be := by
      intro i
      unfold hgswNoiseEval
      calc
        (∑ k : Fin L, bits i k * e i k).natAbs
            ≤ ∑ k : Fin L, (bits i k * e i k).natAbs :=
              natAbs_sum_le (Finset.univ : Finset (Fin L)) (fun k => bits i k * e i k)
        _ ≤ ∑ _k : Fin L, Be := by
              refine Finset.sum_le_sum ?_
              intro k _
              rw [Int.natAbs_mul]
              have hb : (bits i k).natAbs ≤ 1 := (hbits i).1 k
              have hek : (e i k).natAbs ≤ Be := he i k
              calc
                (bits i k).natAbs * (e i k).natAbs ≤ 1 * Be := Nat.mul_le_mul hb hek
                _ = Be := Nat.one_mul Be
        _ = L * Be := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      (∑ i : Fin N, hgswNoiseEval (bits i) (e i)).natAbs
          ≤ ∑ i : Fin N, (hgswNoiseEval (bits i) (e i)).natAbs :=
            natAbs_sum_le (Finset.univ : Finset (Fin N)) (fun i => hgswNoiseEval (bits i) (e i))
      _ ≤ ∑ _i : Fin N, (L * Be) := by
            refine Finset.sum_le_sum ?_
            intro i _
            exact hnoise_i i
      _ = N * (L * Be) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = N * L * Be := by
            rw [← Nat.mul_assoc]
