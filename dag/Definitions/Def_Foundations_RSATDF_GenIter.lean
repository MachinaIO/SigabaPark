import Definitions.Def_Foundations_RSATDF_GenRoundCost

/-!
# The RSA key generator machine: the scans as rejection loops

* `run_scan`: the scan loop with a counter word `w` runs `scanStep` `|w|` times.
* `iter_found`: once the found flag is set, a round only drops `ℓ − 1` coins.
* `iter_scan`: if a round accepts a block `u₀` of `ℓ − 1` coins exactly when
  `2^{ℓ−1} + val u₀ ∈ S`, then `T` rounds over at least `(ℓ − 1) T` coins leave in `RES`/`FD` the
  result of `MachineLemmas.firstGood (ℓ − 1) (2^{ℓ−1} + val ·) S T` (in `ℓ` bits) and drop
  `(ℓ − 1) T` coins.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

theorem val_append' : ∀ (u v : List Bool), val (u ++ v) = val u + 2 ^ u.length * val v
  | [], v => by simp
  | b :: u, v => by
    simp only [List.cons_append, val_cons, val_append' u v, List.length_cons, pow_succ]; ring

/-- A block of `ℓ − 1` coins under a top bit is the `ℓ`-bit word of `2^{ℓ−1} + val u₀`. -/
theorem cand_toBits {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u0 : List Bool) (hu : u0.length = ℓ - 1) :
    u0 ++ [true] = toBits ℓ (2 ^ (ℓ - 1) + val u0) := by
  have h1 : (u0 ++ [true]).length = ℓ := by simp [hu]; omega
  have h2 : val (u0 ++ [true]) = 2 ^ (ℓ - 1) + val u0 := by
    rw [val_append', hu]; simp; ring
  rw [← h2, ← h1, toBits_val]

theorem clean_update {r : Regs} (hc : clean r = r) {t : Fin NM} (ht : t ∉ scr) (v : List Bool) :
    clean (Function.update r t v) = Function.update r t v := by
  funext x
  unfold clean
  by_cases hx : x ∈ scr
  · have : x ≠ t := fun h => ht (h ▸ hx)
    rw [if_pos hx, Function.update_of_ne this, ← hc]; unfold clean; rw [if_pos hx]
  · rw [if_neg hx]

namespace Cfg

variable (c : Cfg)

/-- **The run of a scan.** -/
theorem run_scan {ℓ W : ℕ} (ew : List Bool) {FD RES CMP : Fin NM} (h3 : Regs3 FD RES CMP)
    (r : Regs) (w : List Bool) :
    Prog.run (XProg.flat (c.scan ℓ W ew FD RES CMP)) (c.St (Function.update r rCT w)) =
      c.St (Function.update ((c.scanStep ℓ W ew FD RES CMP)^[w.length] r) rCT []) := by
  rw [← update_St, ← update_St]
  exact Prog.run_loop_iter (c.eM rCT) (XProg.flat (c.body ℓ W ew FD RES CMP)) c.St
    (c.scanStep ℓ W ew FD RES CMP) (fun _ => True)
    (fun a w _ => by rw [update_St, run_body _ _ h3, scanStep_CT _ _ h3, update_St])
    (fun _ _ => trivial) w r trivial

variable {c}

theorem iter_found {ℓ W : ℕ} {ew : List Bool} {FD RES CMP : Fin NM} (h3 : Regs3 FD RES CMP) :
    ∀ (j : ℕ) (r : Regs), clean r = r → r FD ≠ [] →
      (c.scanStep ℓ W ew FD RES CMP)^[j] r =
        Function.update r rR ((r rR).drop ((ℓ - 1) * j))
  | 0, r, _, _ => by simp
  | j + 1, r, hc, hF => by
    have hRs : rR ∉ scr := by decide
    have e1 : c.scanStep ℓ W ew FD RES CMP r = Function.update r rR ((r rR).drop (ℓ - 1)) := by
      unfold scanStep; rw [if_neg (fun h => hF h.1), hc]
    rw [Function.iterate_succ_apply, e1, iter_found h3 j _ (clean_update hc hRs _)
      (by rw [Function.update_of_ne h3.fdR]; exact hF)]
    rw [Function.update_idem, Function.update_self, List.drop_drop]
    congr 2; ring

/-- **`T` rounds of a scan are the rejection loop `firstGood`.** -/
theorem iter_scan {ℓ W : ℕ} {ew : List Bool} {FD RES CMP : Fin NM} (h3 : Regs3 FD RES CMP)
    (hℓ : 1 ≤ ℓ) (hcF : CMP ≠ FD) (hcR : CMP ≠ RES) (S : Finset ℕ) (cmp : List Bool)
    (hS : ∀ u0 : List Bool, u0.length = ℓ - 1 →
      (c.good ℓ W ew (u0 ++ [true]) cmp ↔ 2 ^ (ℓ - 1) + val u0 ∈ S)) :
    ∀ (T : ℕ) (r : Regs), clean r = r → r FD = [] → r CMP = cmp → (ℓ - 1) * T ≤ (r rR).length →
      (c.scanStep ℓ W ew FD RES CMP)^[T] r =
        Function.update (Function.update (Function.update r rR ((r rR).drop ((ℓ - 1) * T))) RES
          ((MachineLemmas.firstGood (ℓ - 1) (fun u0 => 2 ^ (ℓ - 1) + val u0) S T (r rR)).elim
            (r RES) (toBits ℓ))) FD
          ((MachineLemmas.firstGood (ℓ - 1) (fun u0 => 2 ^ (ℓ - 1) + val u0) S T (r rR)).elim []
            (fun _ => [true]))
  | 0, r, _, hF, _, _ => by
    simp only [Function.iterate_zero, id, MachineLemmas.firstGood, Option.elim, Nat.mul_zero,
      List.drop_zero, Function.update_eq_self]
    rw [← hF, Function.update_eq_self]
  | T + 1, r, hc, hF, hC, hlen => by
    have hRs : rR ∉ scr := by decide
    have hlt : ((r rR).take (ℓ - 1)).length = ℓ - 1 := by
      simp only [List.length_take]; apply min_eq_left; nlinarith
    have hgood : c.good ℓ W ew (cand ℓ (r rR)) (r CMP) ↔
        2 ^ (ℓ - 1) + val ((r rR).take (ℓ - 1)) ∈ S := by
      rw [hC]; exact hS _ hlt
    have hfg : MachineLemmas.firstGood (ℓ - 1) (fun u0 => 2 ^ (ℓ - 1) + val u0) S (T + 1) (r rR) =
        if 2 ^ (ℓ - 1) + val ((r rR).take (ℓ - 1)) ∈ S then
          some (2 ^ (ℓ - 1) + val ((r rR).take (ℓ - 1)))
        else MachineLemmas.firstGood (ℓ - 1) (fun u0 => 2 ^ (ℓ - 1) + val u0) S T
          ((r rR).drop (ℓ - 1)) := rfl
    have hd : ((r rR).drop (ℓ - 1)).drop ((ℓ - 1) * T) = (r rR).drop ((ℓ - 1) * (T + 1)) := by
      rw [List.drop_drop]; congr 1; ring
    rw [Function.iterate_succ_apply, hfg]
    by_cases hin : 2 ^ (ℓ - 1) + val ((r rR).take (ℓ - 1)) ∈ S
    · rw [if_pos hin]
      have e1 : c.scanStep ℓ W ew FD RES CMP r = Function.update (Function.update
          (Function.update r rR ((r rR).drop (ℓ - 1))) RES (cand ℓ (r rR))) FD [true] := by
        unfold scanStep; rw [if_pos ⟨hF, hgood.mpr hin⟩, hc]
      have hcl : clean (Function.update (Function.update (Function.update r rR
          ((r rR).drop (ℓ - 1))) RES (cand ℓ (r rR))) FD [true]) = Function.update
            (Function.update (Function.update r rR ((r rR).drop (ℓ - 1))) RES (cand ℓ (r rR))) FD
              [true] :=
        clean_update (clean_update (clean_update hc hRs _) h3.res _) h3.fd _
      rw [e1, iter_found h3 T _ hcl (by rw [Function.update_self]; simp)]
      simp only [Option.elim]
      rw [← cand_toBits hℓ _ hlt]
      have hRF : rR ≠ FD := h3.fdR.symm
      have hRR : rR ≠ RES := h3.resR.symm
      funext t
      by_cases tR : t = rR
      · subst tR
        rw [Function.update_self, Function.update_of_ne hRF, Function.update_of_ne hRR,
          Function.update_self, Function.update_of_ne hRF, Function.update_of_ne hRR,
          Function.update_self, hd]
      · rw [Function.update_of_ne tR]
        by_cases tF : t = FD
        · subst tF; simp
        · by_cases tS : t = RES
          · subst tS; simp [Function.update_apply, tF, cand]
          · simp [Function.update_apply, tF, tS, tR]
    · rw [if_neg hin]
      have e1 : c.scanStep ℓ W ew FD RES CMP r = Function.update r rR ((r rR).drop (ℓ - 1)) := by
        unfold scanStep; rw [if_neg (fun h => hin (hgood.mp h.2)), hc]
      have ih := iter_scan h3 hℓ hcF hcR S cmp hS T (Function.update r rR ((r rR).drop (ℓ - 1)))
        (clean_update hc hRs _) (by rw [Function.update_of_ne h3.fdR]; exact hF)
        (by rw [Function.update_of_ne h3.cmpR]; exact hC)
        (by rw [Function.update_self, List.length_drop]
            have : (ℓ - 1) * (T + 1) = (ℓ - 1) * T + (ℓ - 1) := by ring
            omega)
      rw [e1, ih]
      simp only [Function.update_self, Function.update_of_ne h3.resR, Function.update_idem, hd]

end Cfg

end Foundations.RSATDF.Gen
