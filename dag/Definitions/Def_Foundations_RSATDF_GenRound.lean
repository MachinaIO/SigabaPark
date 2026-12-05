import Definitions.Def_Foundations_RSATDF_GenScan

/-!
# The RSA key generator machine: a scan round as a framed program

`body c ℓ W ew FD RES CMP`: one round of a prime scan (see `Def_Foundations_RSATDF_GenScan`), with
the framed calls of `P` (primality, at length `ℓ`) and `Q` (inverse/coprimality, at width `W`).

* `run_body`: on a register file the round is `scanStep`: drop `ℓ − 1` coins from `R`, clear the
  scratch registers, and if `FD` is blank, `P` accepts the candidate `w = chunk ++ [1]`, `Q`
  accepts `(e, w with its low bit cleared)` and `w ≠ CMP`, set `RES := w`, `FD := [1]`.
* `scanStep_CT`: the round commutes with writes to the loop counter, so the scan loop runs
  `scanStep` once per counter bit (`run_scan`).
* `HX_body`, `HX_scan`: the static bounds; every main register stays below `B`.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

theorem not_mem_scr {t : Fin NM} (ht : t ∉ scr) :
    t ≠ rC ∧ t ≠ rA1 ∧ t ≠ rA2 ∧ t ≠ rFP ∧ t ≠ rFQ ∧ t ≠ rDO ∧ t ≠ rEQF := by
  simpa [scr] using ht

namespace Cfg

variable (c : Cfg)

/-- One round of a scan. -/
def body (ℓ W : ℕ) (ew : List Bool) (FD RES CMP : Fin NM) : XProg c.K :=
  .seq (c.M (buildC (ℓ - 1))) (.seq (c.callP rC rFP) (.seq (c.M (buildA ℓ W ew))
    (.seq (c.callQ rA1 rA2 rFQ rDO) (c.M (post FD RES CMP)))))

/-- The candidate word of a round: the next `ℓ − 1` coins and a top bit. -/
def cand (ℓ : ℕ) (u : List Bool) : List Bool := u.take (ℓ - 1) ++ [true]

/-- The second input of `Q`: the candidate with its low bit cleared, padded to `W` bits. -/
def a2w (ℓ W : ℕ) (w : List Bool) : List Bool := false :: w.tail ++ List.replicate (W - ℓ) false

/-- Whether a round accepts the candidate `w` (compared with `cmp`). -/
def good (ℓ W : ℕ) (ew w cmp : List Bool) : Prop :=
  hd (Prog.run c.P (inputStore c.i0 w) c.o) = true ∧
    hd (Prog.run c.Q (c.inQ ew (a2w ℓ W w)) c.f) = true ∧ w ≠ cmp

instance (ℓ W : ℕ) (ew w cmp : List Bool) : Decidable (c.good ℓ W ew w cmp) := by
  unfold good; infer_instance

/-- **A round on the register file.** -/
def scanStep (ℓ W : ℕ) (ew : List Bool) (FD RES CMP : Fin NM) (r : Regs) : Regs :=
  if r FD = [] ∧ c.good ℓ W ew (cand ℓ (r rR)) (r CMP) then
    Function.update (Function.update (Function.update (clean r) rR ((r rR).drop (ℓ - 1))) RES
      (cand ℓ (r rR))) FD [true]
  else Function.update (clean r) rR ((r rR).drop (ℓ - 1))

/-- The admissible register triples of a scan. -/
structure Regs3 (FD RES CMP : Fin NM) : Prop where
  fd : FD ∉ scr
  res : RES ∉ scr
  cmp : CMP ∉ scr
  fdR : FD ≠ rR
  resR : RES ≠ rR
  cmpR : CMP ≠ rR
  fdres : FD ≠ RES
  fdCT : FD ≠ rCT
  resCT : RES ≠ rCT
  cmpCT : CMP ≠ rCT

theorem regs3_p : Regs3 rFDP rPR rZB := ⟨by decide, by decide, by decide, by decide, by decide,
  by decide, by decide, by decide, by decide, by decide⟩
theorem regs3_q : Regs3 rFDQ rQR rPR := ⟨by decide, by decide, by decide, by decide, by decide,
  by decide, by decide, by decide, by decide, by decide⟩

theorem scanStep_of {ℓ W : ℕ} (ew : List Bool) {FD RES CMP : Fin NM} (r sd : Regs)
    (hFD : sd FD = r FD) (hCMP : sd CMP = r CMP) (hC : sd rC = cand ℓ (r rR))
    (hFP : sd rFP = Prog.run c.P (inputStore c.i0 (cand ℓ (r rR))) c.o)
    (hFQ : sd rFQ = Prog.run c.Q (c.inQ ew (a2w ℓ W (cand ℓ (r rR)))) c.f)
    (hcl : clean sd = Function.update (clean r) rR ((r rR).drop (ℓ - 1))) :
    (if takes FD CMP sd then Function.update (Function.update (clean sd) RES (sd rC)) FD [true]
      else clean sd) = c.scanStep ℓ W ew FD RES CMP r := by
  have htk : takes FD CMP sd ↔ r FD = [] ∧ c.good ℓ W ew (cand ℓ (r rR)) (r CMP) := by
    simp only [takes, good, hFD, hCMP, hC, hFP, hFQ]
  unfold scanStep
  by_cases hT : r FD = [] ∧ c.good ℓ W ew (cand ℓ (r rR)) (r CMP)
  · rw [if_pos (htk.mpr hT), if_pos hT, hcl, hC]
  · rw [if_neg (fun h => hT (htk.mp h)), if_neg hT, hcl]

/-- **The run of a round.** -/
theorem run_body {ℓ W : ℕ} (ew : List Bool) {FD RES CMP : Fin NM} (h3 : Regs3 FD RES CMP)
    (r : Regs) :
    Prog.run (XProg.flat (c.body ℓ W ew FD RES CMP)) (c.St r) =
      c.St (c.scanStep ℓ W ew FD RES CMP r) := by
  show Prog.run (XProg.flat (c.M (post FD RES CMP))) (Prog.run (XProg.flat
    (c.callQ rA1 rA2 rFQ rDO)) (Prog.run (XProg.flat (c.M (buildA ℓ W ew))) (Prog.run (XProg.flat
      (c.callP rC rFP)) (Prog.run (XProg.flat (c.M (buildC (ℓ - 1)))) (c.St r))))) = _
  rw [run_M, run_callP, run_M, run_callQ, run_M, run_post h3.fd h3.res h3.cmp h3.fdres,
    run_buildA, run_buildC]
  congr 1
  have n1 : rC ≠ rR := by decide
  have n2 : rC ≠ rFP := by decide
  have n3 : rA1 ≠ rA2 := by decide
  have n4 : rFQ ≠ rDO := by decide
  have n5 : rFP ≠ rA1 := by decide
  have n6 : rFP ≠ rA2 := by decide
  have n7 : rC ≠ rA1 := by decide
  have n8 : rC ≠ rA2 := by decide
  have n9 : rFP ≠ rFQ := by decide
  have n10 : rFP ≠ rDO := by decide
  have n11 : rC ≠ rFQ := by decide
  have n12 : rC ≠ rDO := by decide
  have n13 : rFP ≠ rR := by decide
  have n14 : rFQ ≠ rR := by decide
  refine c.scanStep_of ew r _ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨h1, h2, h3', h4, h5, h6, -⟩ := not_mem_scr h3.fd
    simp [Function.update_apply, h1, h2, h3', h4, h5, h6, h3.fdR]
  · obtain ⟨h1, h2, h3', h4, h5, h6, -⟩ := not_mem_scr h3.cmp
    simp [Function.update_apply, h1, h2, h3', h4, h5, h6, h3.cmpR]
  · simp [Function.update_apply, n1, n2, n7, n8, n11, n12, cand]
  · simp [Function.update_apply, n1, n2, n5, n6, n9, n10, n7, n8, n11, n12, cand]
  · simp [Function.update_apply, n1, n2, n3, n4, n5, n6, n9, n10, n7, n8, n11, n12, cand, a2w,
      n3.symm, n14]
  · funext t
    unfold clean
    by_cases ht : t ∈ scr
    · have : t ≠ rR := by rintro rfl; exact absurd ht (by decide)
      simp [ht, this]
    · obtain ⟨h1, h2, h3', h4, h5, h6, -⟩ := not_mem_scr ht
      by_cases htR : t = rR
      · subst htR; simp (config := { decide := true }) [Function.update_apply]
      · simp [Function.update_apply, ht, h1, h2, h3', h4, h5, h6, htR]

/-- **A round commutes with writes to the loop counter.** -/
theorem scanStep_CT {ℓ W : ℕ} (ew : List Bool) {FD RES CMP : Fin NM} (h3 : Regs3 FD RES CMP)
    (r : Regs) (w : List Bool) :
    c.scanStep ℓ W ew FD RES CMP (Function.update r rCT w) =
      Function.update (c.scanStep ℓ W ew FD RES CMP r) rCT w := by
  have hRT : rR ≠ rCT := by decide
  have hCTs : rCT ∉ scr := by decide
  have e1 : (Function.update r rCT w) rR = r rR := Function.update_of_ne hRT _ _
  have e2 : (Function.update r rCT w) FD = r FD := Function.update_of_ne h3.fdCT _ _
  have e3 : (Function.update r rCT w) CMP = r CMP := Function.update_of_ne h3.cmpCT _ _
  have e4 : clean (Function.update r rCT w) = Function.update (clean r) rCT w := by
    funext t; unfold clean
    by_cases ht : t ∈ scr
    · have : t ≠ rCT := fun h => hCTs (h ▸ ht)
      simp [ht, this]
    · by_cases h : t = rCT
      · subst h; simp [ht]
      · simp [ht, h]
  unfold scanStep
  rw [e1, e2, e3, e4]
  split_ifs
  · rw [Function.update_comm hRT.symm, Function.update_comm h3.resCT.symm,
      Function.update_comm h3.fdCT.symm]
  · rw [Function.update_comm hRT.symm]

/-! ### Well-formedness -/

theorem pres_emitW {k : ℕ} {o i : Fin k} (h : o ≠ i) :
    ∀ w : List Bool, (NumberKit.emitW o w).Preserves i
  | [] => by simp [NumberKit.emitW, Prog.nop, Prog.Preserves, Prim.writes, Ne.symm h]
  | _ :: w => ⟨by simp [Prog.Preserves, Prim.writes, Ne.symm h], pres_emitW h w⟩

theorem pres_clears {k : ℕ} {z i : Fin k} (hz : z ≠ i) :
    ∀ (l : List (Fin k)), i ∉ l → (clears z l).Preserves i
  | [], _ => by simp [clears, Prog.Preserves, Prim.writes, Ne.symm hz]
  | x :: l, h => by
    refine ⟨?_, pres_clears hz l (fun e => h (List.mem_cons_of_mem _ e))⟩
    simp only [Prog.Preserves, Prim.writes, List.mem_singleton]
    intro e; exact h (e ▸ List.mem_cons_self)

theorem pres_chunk : ∀ n, (chunk n).Preserves rCT
  | 0 => by simp [chunk, Prog.Preserves, Prim.writes]; decide
  | n + 1 => ⟨by simp [Prog.Preserves, Prim.writes]; decide,
      by simp [Prog.Preserves, Prim.writes]; decide, pres_chunk n⟩

theorem pres_buildC (m : ℕ) : (buildC m).Preserves rCT :=
  ⟨by simp [Prog.Preserves, Prim.writes]; decide, pres_chunk m⟩

theorem pres_buildA (ℓ W : ℕ) (ew : List Bool) : (buildA ℓ W ew).Preserves rCT :=
  ⟨by simp [Prog.Preserves, Prim.writes]; decide, pres_emitW (by decide) _,
    by simp [Prog.Preserves, Prim.writes]; decide, by simp [Prog.Preserves, Prim.writes]; decide,
    by simp [Prog.Preserves, Prim.writes]; decide, by simp [Prog.Preserves, Prim.writes]; decide,
    pres_emitW (by decide) _⟩

theorem pres_post {FD RES CMP : Fin NM} (h3 : Regs3 FD RES CMP) :
    (post FD RES CMP).Preserves rCT := by
  have a : ∀ x : Fin NM, x ≠ rCT → (Prog.prim (.copy x rC) : Prog NM).Preserves rCT :=
    fun x hx => by simp [Prog.Preserves, Prim.writes, Ne.symm hx]
  have n : (nop rC : Prog NM).Preserves rCT := by simp [nop, Prog.Preserves, Prim.writes]; decide
  refine ⟨by simp [Prog.Preserves, Prim.writes]; decide, ⟨⟨⟨⟨n, ?_⟩, n⟩, n⟩, n⟩,
    pres_clears (by decide) _ (by decide)⟩
  exact ⟨a RES h3.resCT, by simp [Prog.Preserves, Prim.writes, Ne.symm h3.fdCT],
    by simp [Prog.Preserves, Prim.writes, Ne.symm h3.fdCT]⟩

theorem presX_M (p : Prog NM) (i : Fin NM) (h : p.Preserves i) :
    XProg.Preserves (c.eM i) (c.M p) := fun j hj => by
  rw [c.eM.injective hj]; exact h

theorem presX_callP (src flag i : Fin NM) (hf : flag ≠ i) (hi : i ≠ 0) :
    XProg.Preserves (c.eM i) (c.callP src flag) := by
  refine ⟨?_, fun j hj => absurd hj (c.eM_ne_eP i j).symm, ?_, ?_⟩
  · simp only [XProg.Preserves, Prog.Preserves, Prim.writes, List.mem_singleton]
    exact (c.eM_ne_eP i c.i0)
  · simp only [XProg.Preserves, Prog.Preserves, Prim.writes, List.mem_singleton]
    exact fun e => hf (c.eM.injective e.symm)
  · exact pres_clears (fun e => hi (c.eM.injective e).symm) _ (c.eM_not_mem_P i)

theorem presX_callQ (a1 a2 flag out i : Fin NM) (hf : flag ≠ i) (ho : out ≠ i) (hi : i ≠ 0) :
    XProg.Preserves (c.eM i) (c.callQ a1 a2 flag out) := by
  refine ⟨⟨?_, ?_⟩, fun j hj => absurd hj (c.eM_ne_eQ i j).symm, ?_, ?_, ?_⟩
  · simp only [XProg.Preserves, Prog.Preserves, Prim.writes, List.mem_singleton]
    exact c.eM_ne_eQ i c.i1
  · simp only [XProg.Preserves, Prog.Preserves, Prim.writes, List.mem_singleton]
    exact c.eM_ne_eQ i c.i2
  · simp only [XProg.Preserves, Prog.Preserves, Prim.writes, List.mem_singleton]
    exact fun e => hf (c.eM.injective e.symm)
  · simp only [XProg.Preserves, Prog.Preserves, Prim.writes, List.mem_singleton]
    exact fun e => ho (c.eM.injective e.symm)
  · exact pres_clears (fun e => hi (c.eM.injective e).symm) _ (c.eM_not_mem_Q i)

theorem pres_body (ℓ W : ℕ) (ew : List Bool) {FD RES CMP : Fin NM} (h3 : Regs3 FD RES CMP) :
    XProg.Preserves (c.eM rCT) (c.body ℓ W ew FD RES CMP) :=
  ⟨c.presX_M _ _ (pres_buildC _), c.presX_callP _ _ _ (by decide) (by decide),
    c.presX_M _ _ (pres_buildA _ _ _), c.presX_callQ _ _ _ _ _ (by decide) (by decide) (by decide),
    c.presX_M _ _ (pres_post h3)⟩

theorem wf_chunk : ∀ n, (chunk n).WF
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, wf_chunk n⟩

theorem cf_chunk : ∀ n, (chunk n).CoinFree
  | 0 => rfl
  | n + 1 => by simpa [Prog.CoinFree, chunk, Prog.coinFreeB] using cf_chunk n

theorem lf_chunk : ∀ n, (chunk n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, lf_chunk n⟩

theorem pcount_chunk : ∀ n, pcount (chunk n) = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [chunk, pcount, pcount_chunk n]; ring

theorem lf_buildA (ℓ W : ℕ) (ew : List Bool) : (buildA ℓ W ew).LoopFree :=
  ⟨trivial, Foundations.DHM.lf_emitW _ _, trivial, trivial, trivial, trivial,
    Foundations.DHM.lf_emitW _ _⟩

theorem pcount_buildA (ℓ W : ℕ) (ew : List Bool) :
    pcount (buildA ℓ W ew) = ew.length + (W - ℓ) + 7 := by
  simp only [buildA, pcount, Foundations.DHM.pcount_emitW, List.length_replicate]; ring

theorem lf_post (FD RES CMP : Fin NM) : (post FD RES CMP).LoopFree :=
  ⟨trivial, ⟨⟨⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, lf_clears _ _⟩

theorem pcount_post (FD RES CMP : Fin NM) : pcount (post FD RES CMP) = 20 := rfl

theorem wf_body (ℓ W : ℕ) (ew : List Bool) (FD RES CMP : Fin NM) (hP : c.P.WF) (hQ : c.Q.WF) :
    XProg.WF (c.body ℓ W ew FD RES CMP) :=
  ⟨⟨trivial, wf_chunk _⟩, ⟨trivial, hP, trivial, wf_clears _ _⟩,
    ⟨trivial, NumberKit.wf_emitW _ _, trivial, trivial, trivial, trivial, NumberKit.wf_emitW _ _⟩,
    ⟨⟨trivial, trivial⟩, hQ, trivial, trivial, wf_clears _ _⟩,
    ⟨trivial, ⟨⟨⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, wf_clears _ _⟩⟩

theorem cf_body (ℓ W : ℕ) (ew : List Bool) (FD RES CMP : Fin NM) (hP : c.P.CoinFree)
    (hQ : c.Q.CoinFree) : XProg.CoinFree (c.body ℓ W ew FD RES CMP) := by
  have h1 := cf_chunk (ℓ - 1)
  have h2 := cf_clears (c.eM 0) (List.ofFn c.eP)
  have h3 := cf_clears (c.eM 0) (List.ofFn c.eQ)
  have h4 := cf_clears rC scr
  have h5 := NumberKit.coinFree_emitW rA1 ew
  have h6 := NumberKit.coinFree_emitW rA2 (List.replicate (W - ℓ) false)
  simp only [Prog.CoinFree] at *
  simp [body, XProg.CoinFree, XProg.coinFreeB, Cfg.M, callP, callQ, buildC, buildA, post, setRes,
    nop, Prog.coinFreeB, h1, h2, h3, h4, h5, h6, hP, hQ]

end Cfg

end Foundations.RSATDF.Gen
