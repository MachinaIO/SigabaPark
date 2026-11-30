import Definitions.Def_Foundations_RSATDF_GenFinCost

/-!
# The RSA key generator machine: the whole program and its output

`gProg c ℓ W T ew fb`: draw `2 (ℓ − 1) T` coins onto `R`, set the counter to `T` bits, run the
`p`-scan (`FDP`, `PR`, compared with the blank `ZB`), reset the counter, run the `q`-scan (`FDQ`,
`QR`, compared with `PR`), then the final part.

* `firstGood_take`, `firstGood_mem`: the scan result only reads the first `(ℓ − 1) T` coins, and
  lies in the scanned set.
* `pair2`: the pair chosen from the coins (first half for `p`, second half for `q`, `fb` if a
  scan fails).
* `run_rest_out`: after the coins `u`, the output register holds
  `encodeTuple [n, n ++ d]` for `(p, q) = pair2 …`.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

/-- The counter: `T` ones. -/
def initCT (T : ℕ) : Prog NM :=
  .seq (.prim (.clear rCT)) (NumberKit.emitW rCT (List.replicate T true))

theorem run_initCT (T : ℕ) (r : Regs) :
    Prog.run (initCT T) r = Function.update r rCT (List.replicate T true) := by
  simp only [initCT, run_seq, run_prim, Prim.apply, NumberKit.run_emitW, Function.update_self,
    List.nil_append, Function.update_idem]

section FG

open MachineLemmas

theorem firstGood_take {α : Type} [DecidableEq α] (m : ℕ) (f : List Bool → α) (S : Finset α) :
    ∀ (T : ℕ) (u : List Bool), firstGood m f S T u = firstGood m f S T (u.take (m * T))
  | 0, _ => rfl
  | T + 1, u => by
    simp only [firstGood]
    have h1 : (u.take (m * (T + 1))).take m = u.take m := by
      rw [List.take_take]; congr 1; exact min_eq_left (by nlinarith)
    have h2 : ((u.take (m * (T + 1))).drop m).take (m * T) = (u.drop m).take (m * T) := by
      rw [List.drop_take, List.take_take]; congr 1
      rw [show m * (T + 1) - m = m * T by rw [Nat.mul_succ]; omega]; exact min_self _
    rw [h1, firstGood_take m f S T (u.drop m), firstGood_take m f S T
      ((u.take (m * (T + 1))).drop m), h2]

theorem firstGood_mem {α : Type} [DecidableEq α] (m : ℕ) (f : List Bool → α) (S : Finset α) :
    ∀ (T : ℕ) (u : List Bool) (x : α), firstGood m f S T u = some x → x ∈ S
  | 0, _, _, h => by simp [firstGood] at h
  | T + 1, u, x, h => by
    simp only [firstGood] at h
    split_ifs at h with hS
    · cases h; exact hS
    · exact firstGood_mem m f S T _ x h

end FG

/-- The scan result for `p`. -/
def fgP (ℓ e T : ℕ) (a : List Bool) : Option ℕ :=
  MachineLemmas.firstGood (ℓ - 1) (fun u0 => 2 ^ (ℓ - 1) + val u0) (RSA.goodPrimes ℓ e) T a

/-- The scan result for `q`, given `p`. -/
def fgQ (ℓ e T p : ℕ) (b : List Bool) : Option ℕ :=
  MachineLemmas.firstGood (ℓ - 1) (fun u0 => 2 ^ (ℓ - 1) + val u0) ((RSA.goodPrimes ℓ e).erase p)
    T b

/-- The pair chosen from the two halves of the coins. -/
def pair2 (ℓ e T : ℕ) (fb : ℕ × ℕ) (a b : List Bool) : ℕ × ℕ :=
  (fgP ℓ e T a).elim fb fun p => (fgQ ℓ e T p b).elim fb fun q => (p, q)

namespace Cfg

variable (c : Cfg)

/-- The program after the coins. -/
def rest (ℓ W T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) : XProg c.K :=
  .seq (c.M (initCT T)) (.seq (c.scan ℓ W ew rFDP rPR rZB)
    (.seq (c.M (initCT T)) (.seq (c.scan ℓ W ew rFDQ rQR rPR) (c.fin ℓ W ew fb))))

/-- **The key generator.** -/
def gProg (ℓ W T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) : XProg c.K :=
  .seq (c.M (Foundations.DHM.coinsP rR rH (2 * ((ℓ - 1) * T)))) (c.rest ℓ W T ew fb)

/-- The output words of a pair. -/
def outW (ℓ W e : ℕ) (pq : ℕ × ℕ) : List Bool :=
  encodeTuple [toBits (2 * ℓ) (pq.1 * pq.2), toBits (2 * ℓ) (pq.1 * pq.2) ++
    toBits W (c.dOf W e pq)]

theorem iter_other {ℓ W : ℕ} {ew : List Bool} {FD RES CMP : Fin NM} :
    ∀ (j : ℕ) (r : Regs) (t : Fin NM), t ∉ scr → t ≠ rR → t ≠ FD → t ≠ RES →
      ((c.scanStep ℓ W ew FD RES CMP)^[j] r) t = r t
  | 0, _, _, _, _, _, _ => rfl
  | j + 1, r, t, h1, h2, h3, h4 => by
    rw [Function.iterate_succ_apply, iter_other j _ t h1 h2 h3 h4]
    unfold scanStep
    split_ifs
    · rw [Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h2]
      unfold clean; rw [if_neg h1]
    · rw [Function.update_of_ne h2]; unfold clean; rw [if_neg h1]

theorem ne_of_ge23 {j : Fin NM} (hj : 23 ≤ j.val) {t : Fin NM} (ht : t.val < 23) : j ≠ t :=
  fun e => by rw [e] at hj; omega

theorem not_scr_of_ge23 {j : Fin NM} (hj : 23 ≤ j.val) : j ∉ scr := by
  intro h; simp only [scr, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h <;> (rw [h] at hj; exact absurd hj (by decide))

/-- **The output of the program after the coins.** -/
theorem run_rest_out {ℓ W T e : ℕ} (fb : ℕ × ℕ) (hs : c.Spec ℓ W) (hℓ : 3 ≤ ℓ)
    (h2W : 2 * ℓ + 1 ≤ W) (he : e < 2 ^ W) (hfb : fb ∈ RSA.primePairs ℓ e) (w : List Bool)
    (u : List Bool) (hu : u.length = (ℓ - 1) * T + (ℓ - 1) * T) :
    Prog.run (XProg.flat (c.rest ℓ W T (toBits W e) fb))
        (c.St (Function.update (inputStore rIN w) rR u)) (c.eM rOUT) =
      c.outW ℓ W e (pair2 ℓ e T fb (u.take ((ℓ - 1) * T)) (u.drop ((ℓ - 1) * T))) := by
  have hℓW : ℓ ≤ W := by omega
  set r1 := Function.update (inputStore rIN w) rR u with hr1
  -- facts on the initial register file
  have r1v : ∀ t : Fin NM, t ≠ rIN → t ≠ rR → r1 t = [] := by
    intro t h1 h2; rw [hr1, Function.update_of_ne h2, inputStore, Function.update_of_ne h1]
  have r1R : r1 rR = u := by rw [hr1, Function.update_self]
  have r1c : clean r1 = r1 := by
    funext t; unfold clean; split_ifs with ht
    · refine (r1v t ?_ ?_).symm
      · rintro rfl; exact absurd ht (by decide)
      · rintro rfl; exact absurd ht (by decide)
    · rfl
  -- the `p`-scan
  have hP := iter_scan (c := c) (ℓ := ℓ) (W := W) (ew := toBits W e) regs3_p (by omega)
    (by decide) (by decide) (RSA.goodPrimes ℓ e) []
    (fun u0 hu0 => good_p hs hℓ hℓW he u0 hu0) T r1 r1c (r1v rFDP (by decide) (by decide))
    (r1v rZB (by decide) (by decide)) (by rw [r1R, hu]; omega)
  rw [r1R, firstGood_take] at hP
  -- the run, up to the final part
  have hrun : Prog.run (XProg.flat (c.rest ℓ W T (toBits W e) fb)) (c.St r1) =
      Prog.run (XProg.flat (c.fin ℓ W (toBits W e) fb))
        (c.St (Function.update ((c.scanStep ℓ W (toBits W e) rFDQ rQR rPR)^[T]
          ((c.scanStep ℓ W (toBits W e) rFDP rPR rZB)^[T] r1)) rCT [])) := by
    show Prog.run (XProg.flat (c.fin ℓ W (toBits W e) fb)) (Prog.run (XProg.flat
      (c.scan ℓ W (toBits W e) rFDQ rQR rPR)) (Prog.run (XProg.flat (c.M (initCT T)))
        (Prog.run (XProg.flat (c.scan ℓ W (toBits W e) rFDP rPR rZB))
          (Prog.run (XProg.flat (c.M (initCT T))) (c.St r1))))) = _
    rw [c.run_M, run_initCT, c.run_scan _ regs3_p, List.length_replicate, c.run_M,
      run_initCT, Function.update_idem, c.run_scan _ regs3_q, List.length_replicate]
  rw [hrun]
  set N := (ℓ - 1) * T with hN
  set r2' := (c.scanStep ℓ W (toBits W e) rFDP rPR rZB)^[T] r1 with hr2'
  set r3 := (c.scanStep ℓ W (toBits W e) rFDQ rQR rPR)^[T] r2' with hr3
  have hd : (u.drop N).length = N := by rw [List.length_drop, hu]; omega
  -- facts on `r2'`
  have q2 : ∀ t : Fin NM, t ≠ rR → t ≠ rPR → t ≠ rFDP → r2' t = r1 t := by
    intro t h1 h2 h3
    rw [hP, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
  have r2R : r2' rR = u.drop N := by
    rw [hP]
    simp (config := { decide := true }) [Function.update_apply]
  have r2c : clean r2' = r2' := by
    rw [hP]
    exact clean_update (clean_update (clean_update r1c (by decide) _) (by decide) _) (by decide) _
  have r2FDP : r2' rFDP = (fgP ℓ e T (u.take N)).elim [] (fun _ => [true]) := by
    rw [hP, Function.update_self]; rfl
  have r2PR : r2' rPR = (fgP ℓ e T (u.take N)).elim [] (toBits ℓ) := by
    rw [hP, Function.update_of_ne (by decide),
      Function.update_self, r1v rPR (by decide) (by decide)]; rfl
  have o3 : ∀ t : Fin NM, t ∉ scr → t ≠ rR → t ≠ rFDQ → t ≠ rQR → r3 t = r2' t :=
    fun t h1 h2 h3 h4 => c.iter_other T r2' t h1 h2 h3 h4
  have hB : Blank23 (Function.update r3 rCT []) := fun j hj => by
    rw [Function.update_of_ne (ne_of_ge23 hj (by decide)), o3 j (not_scr_of_ge23 hj)
      (ne_of_ge23 hj (by decide)) (ne_of_ge23 hj (by decide)) (ne_of_ge23 hj (by decide)),
      q2 j (ne_of_ge23 hj (by decide)) (ne_of_ge23 hj (by decide)) (ne_of_ge23 hj (by decide))]
    exact r1v j (ne_of_ge23 hj (by decide)) (ne_of_ge23 hj (by decide))
  have hO : Function.update r3 rCT [] rOUT = [] := by
    rw [Function.update_of_ne (by decide), o3 _ (by decide) (by decide) (by decide) (by decide),
      q2 _ (by decide) (by decide) (by decide)]
    exact r1v _ (by decide) (by decide)
  have e3P : r3 rFDP = r2' rFDP := o3 _ (by decide) (by decide) (by decide) (by decide)
  have e3R : r3 rPR = r2' rPR := o3 _ (by decide) (by decide) (by decide) (by decide)
  have key : ∀ p q : ℕ, (p, q) ∈ RSA.primePairs ℓ e →
      (r3 rFDP = [] ∨ r3 rFDQ = [] → (p, q) = fb) →
      (¬ (r3 rFDP = [] ∨ r3 rFDQ = []) → r3 rPR = toBits ℓ p ∧ r3 rQR = toBits ℓ q) →
      pair2 ℓ e T fb (u.take N) (u.drop N) = (p, q) →
      Prog.run (XProg.flat (c.fin ℓ W (toBits W e) fb)) (c.St (Function.update r3 rCT []))
        (c.eM rOUT) = c.outW ℓ W e (pair2 ℓ e T fb (u.take N) (u.drop N)) := by
    intro p q hpq h1 h2 hpair
    rw [hpair, c.run_fin_out fb hs hℓ h2W he _ hB hO hpq ?_ ?_]
    · rfl
    · simp only [Function.update_of_ne (show rFDP ≠ rCT by decide),
        Function.update_of_ne (show rFDQ ≠ rCT by decide)]; exact h1
    · simp only [Function.update_of_ne (show rFDP ≠ rCT by decide),
        Function.update_of_ne (show rFDQ ≠ rCT by decide),
        Function.update_of_ne (show rPR ≠ rCT by decide),
        Function.update_of_ne (show rQR ≠ rCT by decide)]; exact h2
  rcases hfp : fgP ℓ e T (u.take N) with _ | p
  · refine key fb.1 fb.2 hfb (fun _ => rfl) (fun h => absurd (Or.inl (by
      rw [e3P, r2FDP, hfp]; rfl)) h) (by simp [pair2, hfp])
  · have hpG : p ∈ RSA.goodPrimes ℓ e := firstGood_mem _ _ _ _ _ _ hfp
    have hp2 : p < 2 ^ ℓ := (RSATDF.mem_goodPrimes hpG).2
    have hQ := iter_scan (c := c) (ℓ := ℓ) (W := W) (ew := toBits W e) regs3_q (by omega)
      (by decide) (by decide) ((RSA.goodPrimes ℓ e).erase p) (toBits ℓ p)
      (fun u0 hu0 => good_q hs hℓ hℓW he hp2 u0 hu0) T r2' r2c
      (by rw [q2 _ (by decide) (by decide) (by decide)]; exact r1v _ (by decide) (by decide))
      (by rw [r2PR, hfp]; rfl) (by rw [r2R, hd])
    rw [r2R] at hQ
    have e3FDQ : r3 rFDQ = (fgQ ℓ e T p (u.drop N)).elim [] (fun _ => [true]) := by
      rw [hr3, hQ, Function.update_self]; rfl
    have e3QR : r3 rQR = (fgQ ℓ e T p (u.drop N)).elim (r2' rQR) (toBits ℓ) := by
      rw [hr3, hQ, Function.update_of_ne (by decide), Function.update_self]; rfl
    rcases hfq : fgQ ℓ e T p (u.drop N) with _ | q
    · refine key fb.1 fb.2 hfb (fun _ => rfl) (fun h => absurd (Or.inr (by
        rw [e3FDQ, hfq]; rfl)) h) (by simp [pair2, hfp, hfq])
    · have hqG : q ∈ (RSA.goodPrimes ℓ e).erase p := firstGood_mem _ _ _ _ _ _ hfq
      have hpq : (p, q) ∈ RSA.primePairs ℓ e := by
        rw [Finset.mem_erase] at hqG
        simp only [RSA.primePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hpG, hqG.2⟩, Ne.symm hqG.1⟩
      refine key p q hpq (fun h => ?_) (fun _ => ⟨?_, ?_⟩) (by simp [pair2, hfp, hfq])
      · exfalso
        rcases h with h | h
        · rw [e3P, r2FDP, hfp] at h; simp at h
        · rw [e3FDQ, hfq] at h; simp at h
      · rw [e3R, r2PR, hfp]; rfl
      · rw [e3QR, hfq]; rfl

end Cfg

end Foundations.RSATDF.Gen
