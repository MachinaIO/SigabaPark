import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_Impl_GGM_HMain
import Definitions.Def_Foundations_Impl_GGM_Uniform

/-!
# The GGM handler machine (Theorem 4.10) with polynomial-cost glue

The closed handler machine `GGMHM.hmM` (`Def_Foundations_Impl_GGM_HMain`) uses three table
machines (`Glue.randM` for the selection `selM`, `Glue.fixM` for the `G*` step `gstepM` and output
`gfinM`), chosen by `Classical.choose`, so its constant `hmC` has no known bound. This file
replaces them by explicit loop-free tape programs (`Def_Foundations_GlueP`):

* `jobAsm`: assemble the job word `jobW t z o` from the tapes `26`, `27`, `28`;
* `gstepMP = parseM [1,2,3,4] gstepQ`: on `⟨frame u, z, t, o⟩`, the next job (`run_gstepMP`);
* `gfinMP = parseM [1,2,3,4] (copy 41 4)`: on `jobW t z o`, the word `o` (`run_gfinMP`);
* `selMP = parseCM selIns (nCoins p) selQ`: on the bounded word `info` and `3n` fair coins, the
  word `sF info c` of the selection (`run_selMP`).

Each costs at most `KM · (B + pcount + 1)^2` with `B`, `pcount` linear in the parameters' sizes.
The handler machine `hmMP` is `hmM` with these three machines; its law is the same
(`run_hmMP`) and its cost constant `hmCP` is bounded by `K · sizeK^D` with absolute `K`, `D`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.GGMGP

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.GGM Foundations.GGMHM
open Foundations.GlueP Foundations.ElGamalM Foundations.PRGPar Foundations.Glue Foundations.Iterate

/-! ### Assembling a job word -/

section Job

variable (p : PRG.Params)

/-- Assemble `jobW t z o` (`t`, `z`, `o` on the tapes `26`, `27`, `28`) onto the tape `o1`. -/
def jobAsm (o1 : Fin 42) (B : ℕ) : Prog 42 :=
  putW 30 (PRG.paramsWord p) ⨾ .prim (.copy 31 26) ⨾ frmL 32 B [30, 31] ⨾ .prim (.copy 33 26) ⨾
    frmL o1 B [32, 27, 33, 28]

theorem lf_jobAsm (o1 : Fin 42) (B : ℕ) : (jobAsm p o1 B).LoopFree :=
  ⟨loopFree_putW _ _, trivial, lf_frmL _ _ _, trivial, lf_frmL _ _ _⟩

theorem cf_jobAsm (o1 : Fin 42) (B : ℕ) : (jobAsm p o1 B).CoinFree := by
  have h1 := coinFree_putW (30 : Fin 42) (PRG.paramsWord p)
  have h2 := cf_frmL 32 B [30, 31]
  have h3 := cf_frmL o1 B [32, 27, 33, 28]
  simp only [Prog.CoinFree] at *
  simp [jobAsm, Prog.coinFreeB, *]

theorem pcount_jobAsm (o1 : Fin 42) (B : ℕ) :
    pcount (jobAsm p o1 B) = (PRG.paramsWord p).length + 6 * (5 * B + 2) + 5 := by
  simp only [jobAsm, pcount, pcount_putW, pcount_frmL, List.length_cons, List.length_nil]
  ring

/-- **The job word** on `o1`. -/
theorem run_jobAsm (o1 : Fin 42) (B : ℕ) (s : Store 42)
    (ho : o1 ∉ ([26, 27, 28, 30, 31, 32, 33] : List (Fin 42))) (h32 : s 32 = [])
    (hpw : (PRG.paramsWord p).length ≤ B) (h26 : (s 26).length ≤ B) (h27 : (s 27).length ≤ B)
    (h28 : (s 28).length ≤ B) (hJ : (encodeTuple [PRG.paramsWord p, s 26]).length ≤ B) :
    run (jobAsm p o1 B) s o1 = s o1 ++ jobW p (s 26) (s 27) (s 28) := by
  have ho' : ∀ j ∈ ([26, 27, 28, 30, 31, 32, 33] : List (Fin 42)), o1 ≠ j := fun j hj h => ho (h ▸ hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
  obtain ⟨n26, n27, n28, n30, n31, n32, n33⟩ := ho
  simp only [jobAsm, run_seq, run_putW, run_prim, Prim.apply]
  rw [run_frmL_full 32 B [30, 31] _ (by decide) (by decide) (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [Function.update_apply] <;> omega)]
  rw [run_frmL_full o1 B [32, 27, 33, 28] _ (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨n32, n27, n33, n28⟩)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp [Function.update_apply, clrL, h32, encodeTuple_cons, encodeTuple_nil] at hJ ⊢ <;>
        first | omega | exact hJ)]
  simp [Function.update_apply, clrL, n26, n27, n28, n30, n31, n32, n33, h32, jobW, encodeTuple_cons,
    encodeTuple_nil]

end Job

/-! ### The `G*` step and output -/

section Step

variable (p : PRG.Params) (ell : ℕ)

/-- **The step core**: on `⟨frame u, z, t, o⟩` (tapes `1 … 4`), the job after one round. -/
def gstepQ (B : ℕ) : Prog 42 :=
  rdN 5 1 39 B ⨾
  (.ifBlank 2 (.prim (.copy 26 3) ⨾ .prim (.copy 28 4))
    (.ifBit 2 (.prim (.copy 26 5) ⨾ dropL 26 p.seedLen) (mvL 26 5 p.seedLen) ⨾
      .prim (.copy 27 2) ⨾ .prim (.tail 27) ⨾ .prim (.copy 28 26)) ⨾
  jobAsm p 41 B)

theorem lf_gstepQ (B : ℕ) : (gstepQ p B).LoopFree :=
  ⟨lf_rdN _ _ _ _, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, lf_dropL _ _⟩, lf_mvL _ _ _⟩, trivial, trivial,
    trivial⟩, lf_jobAsm p _ _⟩

theorem cf_gstepQ (B : ℕ) : (gstepQ p B).CoinFree := by
  have h1 := cf_rdN (5 : Fin 42) 1 39 B
  have h2 := cf_dropL (26 : Fin 42) p.seedLen
  have h3 := cf_mvL (26 : Fin 42) 5 p.seedLen
  have h4 := cf_jobAsm p 41 B
  simp only [Prog.CoinFree] at *
  simp [gstepQ, Prog.coinFreeB, *]

theorem pcount_gstepQ (B : ℕ) :
    pcount (gstepQ p B) ≤ 8 * B + 2 + 3 * p.seedLen + 10 + pcount (jobAsm p 41 B) := by
  simp only [gstepQ, pcount, pcount_rdN, pcount_dropL, pcount_mvL]
  omega

/-- The word bound of the step. -/
def gB : ℕ := gstepBound p ell + 2 * (PRG.paramsWord p).length + 2 * p.seedLen + 4

/-- **The step machine** (replaces `gstepM = fixM …`). -/
noncomputable def gstepMP : Machine :=
  parseM [1, 2, 3, 4] (gstepQ p (gB p ell)) (gB p ell) (gstepBound p ell)

/-- The next job (`gnext` with `u = f t`). -/
def gnextU (u t z o : List Bool) : List Bool :=
  if z = [] then jobW p t [] o
  else jobW p (halfW p.seedLen (z.headD false) u) z.tail (halfW p.seedLen (z.headD false) u)

theorem reserved_g : Reserved ([1, 2, 3, 4] : List (Fin 42)) := by
  unfold Reserved; decide

theorem length_halfW_le (b : Bool) (u : List Bool) (hu : u.length = p.seedLen + p.seedLen) :
    (halfW p.seedLen b u).length = p.seedLen := length_halfW _ _ _ hu

/-- **The law of the step machine.** -/
theorem run_gstepMP (u z t o : List Bool) (hn : p.outLen = p.seedLen + p.seedLen)
    (hu : u.length = p.outLen) (ht : t.length = p.seedLen) (hz : z.length ≤ ell)
    (ho : o.length ≤ p.seedLen) :
    (gstepMP p ell).run (encodeTuple [MultiTapeTM.frame u, z, t, o]) =
      PMF.pure (gnextU p u t z o) := by
  have hpw := GGMU.len_pw p
  have hlen : (encodeTuple [MultiTapeTM.frame u, z, t, o]).length ≤ gstepBound p ell := by
    rw [GGM.length_encodeTuple']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tape.Prog.length_frame]
    unfold gstepBound; omega
  rw [gstepMP, run_parseM _ reserved_g _ (lf_gstepQ p _) (cf_gstepQ p _) _ _ _ rfl (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    unfold gB gstepBound
    rcases hw with rfl | rfl | rfl | rfl <;> (try simp only [Tape.Prog.length_frame]) <;> omega) hlen]
  congr 1
  simp only [gstepQ, run_seq]
  rw [run_rdN (o := 5) (x := 1) (d := 39) (by decide) (by decide) (by decide) u [] _ _
    (by simp [ld, updApp, Function.update_apply]) (by simp [ld, updApp, Function.update_apply])
    (by unfold gB gstepBound; omega)]
  set S1 := Function.update (Function.update (ld ([1, 2, 3, 4] : List (Fin 42))
    [MultiTapeTM.frame u, z, t, o]) 5 (ld ([1, 2, 3, 4] : List (Fin 42))
    [MultiTapeTM.frame u, z, t, o] 5 ++ u)) 1 [] with hS1
  have e1 : S1 1 = [] := by simp [hS1]
  have e2 : S1 2 = z := by simp [hS1, ld, updApp, Function.update_apply]
  have e3 : S1 3 = t := by simp [hS1, ld, updApp, Function.update_apply]
  have e4 : S1 4 = o := by simp [hS1, ld, updApp, Function.update_apply]
  have e5 : S1 5 = u := by simp [hS1, ld, updApp, Function.update_apply]
  have eb : ∀ j : Fin 42, 5 < j.val → S1 j = [] := by
    intro j hj
    have : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at hj
    simp [hS1, ld, updApp, Function.update_apply, this]
  have b26 := eb 26 (by decide)
  have b27 := eb 27 (by decide)
  have b28 := eb 28 (by decide)
  have b32 := eb 32 (by decide)
  have b41 := eb 41 (by decide)
  have hB1 : (PRG.paramsWord p).length ≤ gB p ell := by unfold gB; omega
  by_cases hz0 : z = []
  · subst hz0
    rw [run_ifBlank, if_pos e2]
    simp only [run_seq, run_prim, Prim.apply]
    rw [run_jobAsm p 41 _ _ (by decide) (by simp [Function.update_apply, b32]) hB1
      (by simp [Function.update_apply, e3]; unfold gB; omega)
      (by simp [Function.update_apply, b27])
      (by simp [Function.update_apply, e4]; unfold gB; omega)
      (by simp [Function.update_apply, e3, GGM.length_encodeTuple']; unfold gB; omega)]
    simp [Function.update_apply, e3, e4, b27, b41, gnextU]
  · obtain ⟨a, z', rfl⟩ : ∃ a z', z = a :: z' := List.exists_cons_of_ne_nil hz0
    rw [run_ifBlank, if_neg (by rw [e2]; simp)]
    have hT : run (.ifBit 2 (.prim (.copy 26 5) ⨾ dropL 26 p.seedLen) (mvL 26 5 p.seedLen)) S1 26 =
        halfW p.seedLen a u ∧ ∀ j : Fin 42, j ≠ 26 → j ≠ 5 →
          run (.ifBit 2 (.prim (.copy 26 5) ⨾ dropL 26 p.seedLen) (mvL 26 5 p.seedLen)) S1 j = S1 j := by
      rw [run_ifBit, e2]
      cases a
      · rw [if_neg (by simp)]
        rw [run_mvL (by decide)]
        refine ⟨by simp [Function.update_apply, b26, e5, halfW], fun j h1 h2 => ?_⟩
        simp [Function.update_apply, h1, h2]
      · rw [if_pos (by simp)]
        simp only [run_seq, run_prim, Prim.apply]
        rw [run_dropL]
        refine ⟨by simp [Function.update_apply, e5, halfW], fun j h1 h2 => ?_⟩
        simp [Function.update_apply, h1]
    obtain ⟨hT1, hT2⟩ := hT
    have hlh : (halfW p.seedLen a u).length = p.seedLen := length_halfW _ _ _ (hu.trans hn)
    simp only [run_seq, run_prim, Prim.apply]
    generalize run (.ifBit 2 (.prim (.copy 26 5) ⨾ dropL 26 p.seedLen) (mvL 26 5 p.seedLen)) S1 = S2
      at hT1 hT2 ⊢
    rw [run_jobAsm p 41 _ _ (by decide)
      (by simp [Function.update_apply, hT2 32 (by decide) (by decide), b32]) hB1
      (by simp [Function.update_apply, hT1, hlh]; unfold gB; omega)
      (by simp [Function.update_apply, hT2 2 (by decide) (by decide), e2]; simp at hz; unfold gB gstepBound; omega)
      (by simp [Function.update_apply, hT1, hlh]; unfold gB; omega)
      (by simp [Function.update_apply, hT1, hlh, GGM.length_encodeTuple']; unfold gB; omega)]
    simp [Function.update_apply, hT1, hT2 2 (by decide) (by decide), e2,
      hT2 41 (by decide) (by decide), b41, gnextU]

end Step

/-! ### The output and the `G*` machine -/

section Gstar

variable (p : PRG.Params) (ell : ℕ)

/-- **The output machine** (replaces `gfinM = fixM …`): the fourth component. -/
noncomputable def gfinMP : Machine :=
  parseM [1, 2, 3, 4] (.prim (.copy 41 4)) (jobBound p ell + 1) (jobBound p ell)

theorem run_gfinMP (t z o : List Bool) (ht : t.length = p.seedLen) (hz : z.length ≤ ell)
    (ho : o.length ≤ p.seedLen) : (gfinMP p ell).run (jobW p t z o) = PMF.pure o := by
  have hl := length_jobW_le p ell t z o ht hz ho
  rw [gfinMP, jobW, run_parseM _ reserved_g (.prim (.copy 41 4)) trivial rfl _ _ _ rfl (by
    intro w hw
    have := hl
    rw [jobW, GGM.length_encodeTuple'] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    rcases hw with rfl | rfl | rfl | rfl <;> omega) hl]
  simp [ld, updApp, run_prim, Prim.apply]

/-- **The `G*` machine** with the explicit step and output machines. -/
noncomputable def gsMP (G : Machine) : Machine :=
  MLoop.loopMachine G (gstepMP p ell) (gfinMP p ell) (jobBound p ell) (gK p ell)

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- One round. -/
noncomputable def groundLawP (G : Machine) (x : List Bool) : PMF (List Bool) :=
  (G.run ((decL x).getD 0 [])).bind fun w =>
    (gstepMP p ell).run (MultiTapeTM.frame w ++ encodeTuple ((decL x).drop 1))

theorem groundLawP_jobW (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (hn : p.outLen = p.seedLen + p.seedLen) (t z o : List Bool) (ht : t.length = p.seedLen) (hz : z.length ≤ ell)
    (ho : o.length ≤ p.seedLen) :
    groundLawP p ell (g.machine PRG.Alg.gen) (jobW p t z o) = PMF.pure (gnext p f t z o) := by
  unfold groundLawP
  simp only [jobW, decL_encodeTuple, List.getD_cons_zero, List.drop_one, List.tail_cons]
  rw [show PMF.pure (gnext p f t z o) = ((g.machine PRG.Alg.gen).run
      (encodeTuple [PRG.paramsWord p, t])).bind (fun _ => PMF.pure (gnext p f t z o)) from
      (PMF.bind_const _ _).symm]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hw' := PRGPar.out_g p g f hf hfl hL0 t ht w hw
  rw [show MultiTapeTM.frame w ++ encodeTuple [z, t, o] = encodeTuple [w, z, t, o] from rfl, hw',
    run_gstepMP p ell (f t) z t o hn (hfl t ht) ht hz ho]
  rfl

/-- **The law of the `G*` machine.** -/
theorem run_gsMP (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen)
    (hn : p.outLen = p.seedLen + p.seedLen)
    (t z o : List Bool) (ht : t.length = p.seedLen) (hz : z.length ≤ ell)
    (ho : o = t ∨ (z = [] ∧ o = [])) :
    (gsMP p ell (g.machine PRG.Alg.gen)).run (jobW p t z o) =
      PMF.pure (jres p.seedLen f t z o) := by
  set G := g.machine PRG.Alg.gen
  have hfl' : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen :=
    fun s hs => (hfl s hs).trans hn
  have hol : o.length ≤ p.seedLen := by rcases ho with rfl | ⟨-, rfl⟩ <;> simp [ht]
  by_cases h0 : p.seedLen = 0
  · -- no round
    have hK : gK p ell = 0 := by simp [gK, h0]
    have hrun := MLoop.run_loopMachine (M := G) (R := gstepMP p ell) (Q := gfinMP p ell)
      (fun x => PMF.pure x) (fun j y => j = 0 ∧ y = jobW p t z o)
      (fun j y hy => by simp at hy) (fun j y hy => by simp at hy) (jobBound p ell) 0 _ ⟨rfl, rfl⟩
      (length_jobW_le p ell t z o ht hz hol)
    unfold gsMP
    rw [hK, hrun]
    simp only [kpow, PMF.pure_bind]
    rw [run_gfinMP p ell t z o ht hz hol]
    congr 1
    unfold jres
    split_ifs with hz0
    · rfl
    · have hl := length_gstar p.seedLen f hfl' z t ht
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
      rcases ho with rfl | ⟨h, -⟩
      · rw [ht0]
        exact (List.length_eq_zero_iff.mp (by rw [ht0] at hl; omega)).symm
      · exact absurd h hz0
  · have hL0 : 0 < p.outLen := by omega
    have hK : gK p ell = ell := by simp [gK, h0]
    set R0 := jres p.seedLen f t z o
    let Inv : ℕ → List Bool → Prop := fun j y =>
      ∃ t z o, t.length = p.seedLen ∧ z.length ≤ j ∧ j ≤ ell ∧
        (o = t ∨ (z = [] ∧ o = [])) ∧ y = jobW p t z o ∧ jres p.seedLen f t z o = R0
    have hround : ∀ j y, Inv (j + 1) y → ∃ u rest, y = MultiTapeTM.frame u ++ rest ∧
        ((G.run u).bind fun w => (gstepMP p ell).run (MultiTapeTM.frame w ++ rest)) =
          groundLawP p ell G y := by
      rintro j y ⟨t, z, o, -, -, -, -, rfl, -⟩
      refine ⟨encodeTuple [PRG.paramsWord p, t], encodeTuple [z, t, o], ?_, ?_⟩
      · rw [jobW, Tape.Prog.encodeTuple_cons]
      · simp [groundLawP, jobW, decL_encodeTuple]
    have hstep : ∀ j t z o, t.length = p.seedLen → z.length ≤ j + 1 → j + 1 ≤ ell →
        (o = t ∨ (z = [] ∧ o = [])) → jres p.seedLen f t z o = R0 →
        groundLawP p ell G (jobW p t z o) = PMF.pure (gnext p f t z o) ∧
          Inv j (gnext p f t z o) := by
      intro j t z o ht hz hj ho hR
      have hol : o.length ≤ p.seedLen := by rcases ho with rfl | ⟨-, rfl⟩ <;> simp [ht]
      refine ⟨groundLawP_jobW p ell g f hf hfl hL0 hn t z o ht (by omega) hol, ?_⟩
      unfold gnext
      split_ifs with hz0
      · subst hz0
        exact ⟨t, [], o, ht, by simp, by omega, ho, rfl, hR⟩
      · obtain ⟨a, z', rfl⟩ : ∃ a z', z = a :: z' := by
          cases z with
          | nil => exact absurd rfl hz0
          | cons a z' => exact ⟨a, z', rfl⟩
        refine ⟨_, z', _, length_halfW _ _ _ (hfl' t ht), by simp at hz; omega, by omega,
          Or.inl rfl, rfl, ?_⟩
        rw [← hR]
        unfold jres
        simp only [List.headD_cons, List.tail_cons, reduceCtorEq, if_false]
        split_ifs with hz'
        · subst hz'; rfl
        · rfl
    have hinv : ∀ j y, Inv (j + 1) y → ∀ w ∈ (groundLawP p ell G y).support, Inv j w := by
      rintro j y ⟨t, z, o, ht, hz, hj, ho, rfl, hR⟩ w hw
      obtain ⟨h1, h2⟩ := hstep j t z o ht hz hj ho hR
      rw [h1, PMF.support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact h2
    have hkp : ∀ j y, Inv j y → ∃ y', kpow (groundLawP p ell G) j y = PMF.pure y' ∧ Inv 0 y' := by
      intro j
      induction j with
      | zero => intro y hy; exact ⟨y, rfl, hy⟩
      | succ j ih =>
        rintro y ⟨t, z, o, ht, hz, hj, ho, rfl, hR⟩
        obtain ⟨h1, h2⟩ := hstep j t z o ht hz hj ho hR
        obtain ⟨y', hy', hI⟩ := ih _ h2
        refine ⟨y', ?_, hI⟩
        show (groundLawP p ell G _).bind _ = _
        rw [h1, PMF.pure_bind]
        exact hy'
    have h0' : Inv ell (jobW p t z o) := ⟨t, z, o, ht, hz, le_rfl, ho, rfl, rfl⟩
    obtain ⟨y', hy', t', z', o', ht', hz', -, ho', rfl, hR'⟩ := hkp ell _ h0'
    have hz0 : z' = [] := List.length_eq_zero_iff.mp (by omega)
    subst hz0
    have hol' : o'.length ≤ p.seedLen := by rcases ho' with rfl | ⟨-, rfl⟩ <;> simp [ht']
    unfold gsMP
    rw [hK, MLoop.run_loopMachine (groundLawP p ell G) Inv hround hinv (jobBound p ell) ell _ h0'
      (length_jobW_le p ell t z o ht hz hol), hy', PMF.pure_bind,
      run_gfinMP p ell t' [] o' ht' (Nat.zero_le _) hol']
    rw [← hR']
    simp [jres]


end Gstar

/-! ### The selection: blocks -/

section SelBlocks

variable (p : PRG.Params)

/-- A threshold flag: `o ≠ []` iff `m ≤ |s i|` (`run_geT`, `geT_ne_nil_iff`). -/
def geT (o i : Fin 42) (m : ℕ) : Prog 42 :=
  if m = 0 then .prim (.snoc o true) else .prim (.copy o i) ⨾ dropL o (m - 1)

/-- The word of the threshold flag. -/
def geW (m : ℕ) (w : List Bool) : List Bool := if m = 0 then [true] else w.drop (m - 1)

theorem run_geT (o i : Fin 42) (m : ℕ) (s : Store 42) (ho : s o = []) :
    run (geT o i m) s = Function.update s o (geW m (s i)) := by
  unfold geT geW
  split_ifs
  · simp [run_prim, Prim.apply, ho]
  · rw [run_seq, run_prim, run_dropL]
    simp [Prim.apply]

theorem geW_ne_nil_iff (m : ℕ) (w : List Bool) : geW m w ≠ [] ↔ m ≤ w.length := by
  unfold geW
  split_ifs with h
  · simp [h]
  · rw [Ne, List.drop_eq_nil_iff]; omega

theorem lf_geT (o i : Fin 42) (m : ℕ) : (geT o i m).LoopFree := by
  unfold geT; split_ifs
  · trivial
  · exact ⟨trivial, lf_dropL _ _⟩

theorem cf_geT (o i : Fin 42) (m : ℕ) : (geT o i m).CoinFree := by
  unfold geT; split_ifs
  · rfl
  · have := cf_dropL o (m - 1)
    simp only [Prog.CoinFree] at this ⊢
    simp [Prog.coinFreeB, this]

theorem pcount_geT (o i : Fin 42) (m : ℕ) : pcount (geT o i m) ≤ m + 2 := by
  unfold geT; split_ifs
  · simp [pcount]
  · simp only [pcount, pcount_dropL]; omega

/-- The value `(true, s)` (tapes `18`, `19`). -/
def tsP : Prog 42 := .prim (.snoc 18 true) ⨾ .prim (.copy 19 13)

/-- **The new value** (`selC`): flags on `15` (`ℓ ≤ ω`), `7` (`lt`), `8` (`eq`); words `12` (`r`),
`13` (`s`), `14` (`pr`). -/
def newV : Prog 42 :=
  .ifBlank 15 (.ifBlank 7 (.ifBit 8 (.prim (.snoc 18 false) ⨾ .prim (.copy 19 12)) tsP)
    (.prim (.snoc 18 false) ⨾ .prim (.copy 19 14))) tsP

/-- The value chosen by `newV`. -/
def selCP (g lt eq R s pr : List Bool) : Bool × List Bool :=
  if g ≠ [] then (true, s) else if lt ≠ [] then (false, pr)
  else if eq.headD false = true then (false, R) else (true, s)

theorem run_newV (s : Store 42) :
    run newV s = Function.update (Function.update s 18
      (s 18 ++ [(selCP (s 15) (s 7) (s 8) (s 12) (s 13) (s 14)).1])) 19
      (selCP (s 15) (s 7) (s 8) (s 12) (s 13) (s 14)).2 := by
  unfold newV tsP selCP
  by_cases h15 : s 15 = []
  · by_cases h7 : s 7 = []
    · by_cases h8 : hd (s 8) = true
      · rw [run_ifBlank, if_pos h15, run_ifBlank, if_pos h7, run_ifBit, if_pos h8]
        simp only [hd] at h8
        simp only [h15, h7, ne_eq, not_true_eq_false, if_false, if_pos h8, run_seq, run_prim,
          Prim.apply, List.nil_append]
        simp [Function.update_apply]
      · rw [run_ifBlank, if_pos h15, run_ifBlank, if_pos h7, run_ifBit, if_neg h8]
        simp only [hd] at h8
        simp only [h15, h7, ne_eq, not_true_eq_false, if_false, if_neg h8, run_seq, run_prim,
          Prim.apply, List.nil_append]
        simp [Function.update_apply]
    · simp [run_ifBlank, h15, h7, run_seq, run_prim, Prim.apply, Function.update_apply]
  · simp [run_ifBlank, h15, run_seq, run_prim, Prim.apply, Function.update_apply]

/-- **A known value** (`isSeed` on `4`, the word on `5`). -/
def knownV : Prog 42 :=
  .ifBit 4 (.prim (.snoc 18 true)) (.prim (.snoc 18 false)) ⨾ .prim (.copy 19 5)

theorem run_knownV (s : Store 42) :
    run knownV s = Function.update (Function.update s 18 (s 18 ++ [(s 4).headD false])) 19 (s 5) := by
  unfold knownV
  rcases h : s 4 with _ | ⟨b, r⟩
  · simp [run_seq, run_ifBit, run_prim, Prim.apply, h, Function.update_apply]
  · cases b <;> simp [run_seq, run_ifBit, run_prim, Prim.apply, h, Function.update_apply]

/-- **The appended entry**: `frame (encE (node, value))` onto `20` (node `10`, value `18`, `19`). -/
def appP (B : ℕ) : Prog 42 :=
  .prim (.copy 22 10) ⨾ .prim (.copy 23 18) ⨾ .prim (.copy 24 19) ⨾ frmL 25 B [22, 23, 24] ⨾
    frmN 20 25 B

theorem run_appP (B : ℕ) (s : Store 42) (h25 : s 25 = []) (h10 : (s 10).length ≤ B)
    (h18 : (s 18).length ≤ B) (h19 : (s 19).length ≤ B)
    (hE : (encodeTuple [s 10, s 18, s 19]).length ≤ B) :
    run (appP B) s 20 = s 20 ++ MultiTapeTM.frame (encodeTuple [s 10, s 18, s 19]) ∧
      ∀ j : Fin 42, j ∉ ([20, 22, 23, 24, 25] : List (Fin 42)) → run (appP B) s j = s j := by
  simp only [appP, run_seq, run_prim, Prim.apply]
  rw [run_frmL_full 25 B [22, 23, 24] _ (by decide) (by decide) (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [Function.update_apply] <;> omega)]
  rw [run_frmN (by decide) B _ (by simp [Function.update_apply, clrL, h25]; exact hE)]
  refine ⟨by simp [Function.update_apply, clrL, h25], fun j hj => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j20, j22, j23, j24, j25⟩ := hj
  simp [Function.update_apply, clrL, j20, j22, j23, j24, j25]

/-- The job of a value `(b, w)` and the rest `C.drop j` of the query (`mkJobT`). -/
def mkJobP (b : Bool) (w rest : List Bool) : List Bool × List Bool × List Bool :=
  if b then (w, rest, w)
  else (halfW p.seedLen (rest.headD false) w, rest.tail, halfW p.seedLen (rest.headD false) w)

/-- **The job** onto `26`, `27`, `28` (value `18`, `19`; rest `9`). -/
def mkJob : Prog 42 :=
  .ifBit 18 (.prim (.copy 26 19) ⨾ .prim (.copy 27 9) ⨾ .prim (.copy 28 19))
    (.ifBit 9 (.prim (.copy 26 19) ⨾ dropL 26 p.seedLen) (mvL 26 19 p.seedLen) ⨾
      .prim (.copy 27 9) ⨾ .prim (.tail 27) ⨾ .prim (.copy 28 26))

theorem run_mkJob (b : Bool) (s : Store 42) (h18 : s 18 = [b]) (h26 : s 26 = []) :
    run (mkJob p) s 26 = (mkJobP p b (s 19) (s 9)).1 ∧
      run (mkJob p) s 27 = (mkJobP p b (s 19) (s 9)).2.1 ∧
      run (mkJob p) s 28 = (mkJobP p b (s 19) (s 9)).2.2 ∧
      ∀ j : Fin 42, j ∉ ([19, 26, 27, 28] : List (Fin 42)) → run (mkJob p) s j = s j := by
  unfold mkJob mkJobP
  cases b
  · rw [run_ifBit, h18, if_neg (by simp)]
    simp only [run_seq, run_prim, Prim.apply]
    rcases h9 : s 9 with _ | ⟨a, r⟩
    · rw [run_ifBit, if_neg (by simp [h9]), run_mvL (by decide)]
      refine ⟨by simp [Function.update_apply, h26, h9, halfW],
        by simp [Function.update_apply, h9], by simp [Function.update_apply, h26, h9, halfW], ?_⟩
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp [Function.update_apply, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
    · cases a
      · rw [run_ifBit, if_neg (by simp [h9]), run_mvL (by decide)]
        refine ⟨by simp [Function.update_apply, h26, h9, halfW],
          by simp [Function.update_apply, h9], by simp [Function.update_apply, h26, h9, halfW], ?_⟩
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        simp [Function.update_apply, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
      · rw [run_ifBit, if_pos (by simp [h9]), run_seq, run_prim, Prim.apply, run_dropL]
        refine ⟨by simp [Function.update_apply, h9, halfW],
          by simp [Function.update_apply, h9], by simp [Function.update_apply, h9, halfW], ?_⟩
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        simp [Function.update_apply, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
  · rw [run_ifBit, h18, if_pos (by simp)]
    simp only [run_seq, run_prim, Prim.apply]
    refine ⟨by simp [Function.update_apply], by simp [Function.update_apply],
      by simp [Function.update_apply], ?_⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp [Function.update_apply, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

end SelBlocks

/-! ### The selection program -/

section Sel

variable (p : PRG.Params) (ell : ℕ)

theorem run_jobAsm_other (o1 : Fin 42) (B : ℕ) (s : Store 42) (j : Fin 42)
    (hj : j ∉ ([27, 28, 30, 31, 32, 33] : List (Fin 42))) (hjo : j ≠ o1) :
    run (jobAsm p o1 B) s j = s j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j27, j28, j30, j31, j32, j33⟩ := hj
  simp only [jobAsm, run_seq]
  rw [run_frmL_other o1 B _ _ j hjo (by simp [j32, j27, j33, j28]), run_prim,
    Prim.apply, Function.update_of_ne j33, run_frmL_other 32 B _ _ j j32 (by simp [j30, j31]),
    run_prim, Prim.apply, Function.update_of_ne j31, run_putW, Function.update_of_ne j30]

/-- No job: `t = 0^n`. -/
def noJob : Prog 42 := zerosL 26 p.seedLen

/-- The branch of a query of the right length. -/
def mainB (B : ℕ) : Prog 42 :=
  .ifBlank 3 (.ifBlank 6 (noJob p) (newV ⨾ appP B ⨾ mkJob p)) (knownV ⨾ mkJob p)

/-- **The prelude**: coins `s`, `pr` (`13`, `14`); node `10`, rest `9` (`takeL`); the flags
`15` (`ℓ ≤ ω`), `16`, `17` (`|C| = ℓ`). -/
def preP : Prog 42 :=
  mvL 13 38 p.seedLen ⨾ .prim (.copy 14 38) ⨾ .prim (.copy 9 1) ⨾ .prim (.copy 11 2) ⨾
    takeL ell ⨾ geT 15 2 ell ⨾ .prim (.copy 16 1) ⨾ dropL 16 ell ⨾ geT 17 1 ell

/-- The branches. -/
def brP (B : ℕ) : Prog 42 := .ifBlank 16 (.ifBlank 17 (noJob p) (mainB p B)) (noJob p)

/-- **The selection core** (input tapes `selIns`, coins on `38`). -/
def selQ (B : ℕ) : Prog 42 := preP p ell ⨾ brP p B ⨾ jobAsm p 34 B ⨾ frmL 41 B [34, 20]

/-- The input tapes of the selection: `C, W, found, isSeed, word, cap, lt, eq, r`. -/
def selIns : List (Fin 42) := [1, 2, 3, 4, 5, 6, 7, 8, 12]

theorem reserved_sel : Reserved selIns := by unfold Reserved selIns; decide

theorem run_geT' (o i : Fin 42) (m : ℕ) (s : Store 42) :
    run (geT o i m) s = Function.update s o (if m = 0 then s o ++ [true] else (s i).drop (m - 1)) := by
  unfold geT
  split_ifs
  · simp [run_prim, Prim.apply]
  · rw [run_seq, run_prim, run_dropL]
    simp [Prim.apply]

theorem length_halfW_le' (n : ℕ) (b : Bool) (w : List Bool) : (halfW n b w).length ≤ w.length := by
  unfold halfW; split_ifs <;> simp

theorem mkJobP_eq (j : ℕ) (b : Bool) (w C : List Bool) :
    mkJobP p b w (C.drop j) = mkJobT p j (b, w) C := by
  unfold mkJobP mkJobT
  have h1 : (C.drop j).headD false = C.getD j false := by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  have h2 : (C.drop j).tail = C.drop (j + 1) := by rw [List.tail_drop]
  cases b <;> simp [h1, h2]

theorem selCP_eq (W lt eq R s pr : List Bool) (heq : eq.length ≤ 1) :
    selCP (geW ell W) lt eq R s pr = selC ell W.length lt eq R s pr := by
  unfold selCP selC
  have hg := geW_ne_nil_iff ell W
  have he : (eq.headD false = true) ↔ eq = [true] := by
    rcases eq with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp
    · cases a <;> simp
    · simp at heq
  by_cases h1 : ell ≤ W.length
  · simp [hg.mpr h1, h1]
  · have : geW ell W = [] := by by_contra h; exact h1 (hg.mp h)
    simp only [this, ne_eq, not_true_eq_false, if_false, h1]
    by_cases h2 : lt = []
    · simp only [h2, not_true_eq_false, if_false]
      by_cases h3 : eq = [true]
      · rw [if_pos (he.mpr h3), if_pos h3]
      · rw [if_neg (fun h => h3 (he.mp h)), if_neg h3]
    · simp [h2]

/-- **The tail of the selection**: the job word of `26`, `27`, `28` and the appended bits `20`. -/
theorem run_selTail (B : ℕ) (S : Store 42) (h32 : S 32 = []) (h34 : S 34 = []) (h41 : S 41 = [])
    (hT : (S 26).length ≤ 2 * p.seedLen) (hZ : (S 27).length ≤ ell + 1)
    (hO : (S 28).length ≤ 2 * p.seedLen) (hA : (S 20).length ≤ 4 * ell + 8 * p.seedLen + 16)
    (hB : 4 * (PRG.paramsWord p).length + 16 * p.seedLen + 4 * ell + 40 ≤ B) :
    run (jobAsm p 34 B ⨾ frmL 41 B [34, 20]) S 41 =
      encodeTuple [jobW p (S 26) (S 27) (S 28), S 20] := by
  rw [run_seq]
  have hJ := run_jobAsm p 34 B S (by decide) h32 (by omega) (by omega) (by omega) (by omega)
    (by rw [GGM.length_encodeTuple']; simp; omega)
  have h20 := run_jobAsm_other p 34 B S 20 (by decide) (by decide)
  have h41' := run_jobAsm_other p 34 B S 41 (by decide) (by decide)
  rw [run_frmL 41 B [34, 20] _ (by decide) (by decide) (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [hJ, h34, List.nil_append, length_jobW]; omega
    · rw [h20]; omega)]
  rw [h41', h41, List.nil_append]
  simp [hJ, h20, h34]

end Sel

/-! ### The law of the selection program -/

section SelLaw

variable (p : PRG.Params) (ell : ℕ)

theorem length_mkJobP (b : Bool) (w rest : List Bool) :
    (mkJobP p b w rest).1.length ≤ w.length ∧ (mkJobP p b w rest).2.1.length ≤ rest.length ∧
      (mkJobP p b w rest).2.2.length ≤ w.length := by
  unfold mkJobP
  cases b
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨length_halfW_le' _ _ _, by simp, length_halfW_le' _ _ _⟩
  · simp

/-- **The selection core computes `sF`** on the words `info` of the handler. -/
theorem run_selQ (B : ℕ) (C W F S V K LT EQ R c : List Bool)
    (hc : c.length = p.seedLen + (p.seedLen + p.seedLen)) (hC : C.length ≤ ell + 1)
    (hR : R.length ≤ 2 * p.seedLen) (hV : V.length ≤ 2 * p.seedLen) (hEQ : EQ.length ≤ 1)
    (hB : 4 * (PRG.paramsWord p).length + 16 * p.seedLen + 4 * ell + 40 ≤ B) :
    run (selQ p ell B) (Function.update (ld selIns [C, W, F, S, V, K, LT, EQ, R]) 38 c) 41 =
      sF p ell (encodeTuple [C, W, F, S, V, K, LT, EQ, R]) c := by
  set S0 := Function.update (ld selIns [C, W, F, S, V, K, LT, EQ, R]) 38 c with hS0
  obtain ⟨S1, hS1⟩ : ∃ S1, run (preP p ell) S0 = S1 := ⟨_, rfl⟩
  have hS1' := hS1
  simp only [preP, run_seq, run_prim, Prim.apply, run_mvL (show (13 : Fin 42) ≠ 38 by decide),
    run_takeL, run_dropL, run_geT'] at hS1'
  set j := min ell W.length with hj
  have f1 : S1 1 = C := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f2 : S1 2 = W := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f3 : S1 3 = F := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f4 : S1 4 = S := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f5 : S1 5 = V := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f6 : S1 6 = K := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f7 : S1 7 = LT := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f8 : S1 8 = EQ := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f12 : S1 12 = R := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f13 : S1 13 = c.take p.seedLen := by
    rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f14 : S1 14 = c.drop p.seedLen := by
    rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f9 : S1 9 = C.drop j := by rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply, hj]
  have f10 : S1 10 = C.take j := by
    rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply, hj]
  have f15 : S1 15 = geW ell W := by
    rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply, geW]
  have f16 : S1 16 = C.drop ell := by
    rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply]
  have f17 : S1 17 = geW ell C := by
    rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply, geW]
  have fb : ∀ i : Fin 42, i ∈ ([18, 19, 20, 25, 26, 27, 28, 32, 34, 41] : List (Fin 42)) →
      S1 i = [] := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [← hS1']; simp [hS0, ld, updApp, selIns, Function.update_apply])
  have b18 := fb 18 (by decide); have b19 := fb 19 (by decide); have b20 := fb 20 (by decide)
  have b25 := fb 25 (by decide); have b26 := fb 26 (by decide); have b27 := fb 27 (by decide)
  have b28 := fb 28 (by decide); have b32 := fb 32 (by decide); have b34 := fb 34 (by decide)
  have b41 := fb 41 (by decide)
  have hjl : j ≤ ell := by rw [hj]; exact Nat.min_le_left _ _
  rw [selQ, run_seq, hS1, run_seq]
  have hsF : ∀ T Z O A : List Bool, (sT p ell (encodeTuple [C, W, F, S, V, K, LT, EQ, R]) c) =
      ((T, Z, O), A) → sF p ell (encodeTuple [C, W, F, S, V, K, LT, EQ, R]) c =
        encodeTuple [jobW p T Z O, A] := by
    intro T Z O A h
    unfold sF; rw [h]
  -- the case without a job
  have hNo : ∀ (S2 : Store 42), S2 = run (noJob p) S1 →
      run (jobAsm p 34 B ⨾ frmL 41 B [34, 20]) S2 41 =
        encodeTuple [jobW p (List.replicate p.seedLen false) [] [], []] := by
    intro S2 hS2
    rw [noJob, run_zerosL] at hS2
    subst hS2
    rw [run_selTail p ell B _ (by simp [Function.update_apply, b32]) (by simp [Function.update_apply, b34])
      (by simp [Function.update_apply, b41]) (by simp [Function.update_apply, b26]; omega)
      (by simp [Function.update_apply, b27]) (by simp [Function.update_apply, b28])
      (by simp [Function.update_apply, b20]) hB]
    simp [Function.update_apply, b26, b27, b28, b20]
  by_cases hCl : C.length = ell
  · have h16 : S1 16 = [] := by rw [f16]; simp [hCl]
    have h17 : S1 17 ≠ [] := by rw [f17]; exact (geW_ne_nil_iff ell C).mpr (by omega)
    have hbr : run (brP p B) S1 = run (mainB p B) S1 := by
      rw [brP, run_ifBlank, if_pos h16, run_ifBlank, if_neg h17]
    rw [hbr]
    by_cases hF : F = []
    · by_cases hK : K = []
      · -- the capacity is reached
        rw [mainB, run_ifBlank, if_pos (by rw [f3, hF]), run_ifBlank, if_pos (by rw [f6, hK]),
          hNo _ rfl]
        symm; apply hsF
        simp [sT, hCl, hF, hK, noJobT]
      · -- a new node
        rw [mainB, run_ifBlank, if_pos (by rw [f3, hF]), run_ifBlank, if_neg (by rw [f6]; exact hK),
          show run (newV ⨾ appP B ⨾ mkJob p) S1 = run (mkJob p) (run (appP B) (run newV S1)) from rfl,
          run_newV]
        set v := selCP (S1 15) (S1 7) (S1 8) (S1 12) (S1 13) (S1 14) with hv
        have hv' : v = selC ell W.length LT EQ R (c.take p.seedLen) (c.drop p.seedLen) := by
          rw [hv, f15, f7, f8, f12, f13, f14]; exact selCP_eq ell W LT EQ R _ _ hEQ
        have hvl : v.2.length ≤ 2 * p.seedLen := by
          rw [hv']; unfold selC; split_ifs <;> simp <;> omega
        set S1a := Function.update (Function.update S1 18 (S1 18 ++ [v.1])) 19 v.2 with hS1a
        have hC10 : (C.take j).length ≤ ell + 1 := by simp; omega
        obtain ⟨hA1, hA2⟩ := run_appP B S1a (by simp [hS1a, Function.update_apply, b25])
          (by simp [hS1a, Function.update_apply, f10]; omega)
          (by simp [hS1a, Function.update_apply, b18]; omega)
          (by simp [hS1a, Function.update_apply]; omega)
          (by simp [hS1a, Function.update_apply, f10, b18, GGM.length_encodeTuple']; omega)
        set S1b := run (appP B) S1a with hS1b
        have g18 : S1b 18 = [v.1] := by rw [hA2 18 (by decide)]; simp [hS1a, b18]
        have g19 : S1b 19 = v.2 := by rw [hA2 19 (by decide)]; simp [hS1a]
        have g9 : S1b 9 = C.drop j := by rw [hA2 9 (by decide)]; simp [hS1a, Function.update_apply, f9]
        have g26 : S1b 26 = [] := by rw [hA2 26 (by decide)]; simp [hS1a, Function.update_apply, b26]
        have g20 : S1b 20 = MultiTapeTM.frame (encodeTuple [C.take j, [v.1], v.2]) := by
          rw [hA1]; simp [hS1a, Function.update_apply, b20, f10, b18]
        obtain ⟨k26, k27, k28, kO⟩ := run_mkJob p v.1 S1b g18 g26
        have kl := length_mkJobP p v.1 v.2 (C.drop j)
        have hCd : (C.drop j).length ≤ ell + 1 := by simp; omega
        rw [run_selTail p ell B _ (by rw [kO 32 (by decide), hA2 32 (by decide)]; simp [hS1a, b32])
          (by rw [kO 34 (by decide), hA2 34 (by decide)]; simp [hS1a, b34])
          (by rw [kO 41 (by decide), hA2 41 (by decide)]; simp [hS1a, b41])
          (by rw [k26, g19, g9]; exact kl.1.trans hvl)
          (by rw [k27, g19, g9]; exact kl.2.1.trans hCd)
          (by rw [k28, g19, g9]; exact kl.2.2.trans hvl)
          (by rw [kO 20 (by decide), g20]; simp [GGM.length_encodeTuple']; omega) hB]
        rw [k26, k27, k28, kO 20 (by decide), g19, g9, g20, mkJobP_eq]
        symm; apply hsF
        simp only [sT, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, hCl, ne_eq,
          not_true_eq_false, if_false, hF, hK, not_false_eq_true, if_true, ← hj, ← hv']
        rfl
    · -- a known node
      rw [mainB, run_ifBlank, if_neg (by rw [f3]; exact hF),
        show run (knownV ⨾ mkJob p) S1 = run (mkJob p) (run knownV S1) from rfl, run_knownV]
      set S1a := Function.update (Function.update S1 18 (S1 18 ++ [(S1 4).headD false])) 19 (S1 5)
        with hS1a
      obtain ⟨k26, k27, k28, kO⟩ := run_mkJob p ((S1 4).headD false) S1a
        (by simp [hS1a, b18]) (by simp [hS1a, Function.update_apply, b26])
      have kl := length_mkJobP p ((S1 4).headD false) V (C.drop j)
      have hCd : (C.drop j).length ≤ ell + 1 := by simp; omega
      have a19 : S1a 19 = V := by simp [hS1a, f5]
      have a9 : S1a 9 = C.drop j := by simp [hS1a, Function.update_apply, f9]
      rw [run_selTail p ell B _ (by rw [kO 32 (by decide)]; simp [hS1a, b32])
        (by rw [kO 34 (by decide)]; simp [hS1a, b34])
        (by rw [kO 41 (by decide)]; simp [hS1a, b41])
        (by rw [k26, a19, a9]; exact kl.1.trans hV)
        (by rw [k27, a19, a9]; exact kl.2.1.trans hCd)
        (by rw [k28, a19, a9]; exact kl.2.2.trans hV)
        (by rw [kO 20 (by decide)]; simp [hS1a, b20]) hB]
      rw [k26, k27, k28, kO 20 (by decide), a19, a9, f4, mkJobP_eq]
      simp only [hS1a, Function.update_of_ne (show (20 : Fin 42) ≠ 19 by decide),
        Function.update_of_ne (show (20 : Fin 42) ≠ 18 by decide), b20]
      symm; apply hsF
      simp only [sT, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, hCl, ne_eq,
        not_true_eq_false, if_false, hF, not_false_eq_true, if_true, ← hj]
  · have hbr : run (brP p B) S1 = run (noJob p) S1 := by
      rw [brP, run_ifBlank]
      split_ifs with h16
      · have h17 : S1 17 = [] := by
          rw [f17]
          by_contra h
          have := (geW_ne_nil_iff ell C).mp h
          rw [f16, List.drop_eq_nil_iff] at h16
          omega
        rw [run_ifBlank, if_pos h17]
      · rfl
    rw [hbr, hNo _ rfl]
    symm; apply hsF
    simp [sT, hCl, noJobT]

end SelLaw

/-! ### The selection machine -/

section SelM

variable (p : PRG.Params) (ell t1 : ℕ)

theorem lf_selQ (B : ℕ) : (selQ p ell B).LoopFree := by
  refine ⟨⟨lf_mvL _ _ _, trivial, trivial, trivial, lf_takeL _, lf_geT _ _ _, trivial, lf_dropL _ _,
    lf_geT _ _ _⟩, ⟨⟨lf_zerosL _ _, ⟨⟨lf_zerosL _ _, ?_, ?_⟩, ?_, ?_⟩⟩, lf_zerosL _ _⟩,
    lf_jobAsm p _ _, lf_frmL _ _ _⟩
  · exact ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩
  · exact ⟨⟨trivial, trivial, trivial, lf_frmL _ _ _, lf_frmN _ _ _⟩,
      ⟨trivial, trivial, trivial⟩, ⟨⟨trivial, lf_dropL _ _⟩, lf_mvL _ _ _⟩, trivial, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, trivial⟩
  · exact ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, lf_dropL _ _⟩, lf_mvL _ _ _⟩, trivial, trivial,
      trivial⟩

theorem cf_selQ (B : ℕ) : (selQ p ell B).CoinFree := by
  have a1 := cf_mvL (13 : Fin 42) 38 p.seedLen
  have a2 := cf_takeL ell
  have a3 := cf_geT (15 : Fin 42) 2 ell
  have a4 := cf_dropL (16 : Fin 42) ell
  have a5 := cf_geT (17 : Fin 42) 1 ell
  have a6 := cf_zerosL (26 : Fin 42) p.seedLen
  have a7 := cf_frmL 25 B [22, 23, 24]
  have a8 := cf_frmN (20 : Fin 42) 25 B
  have a9 := cf_dropL (26 : Fin 42) p.seedLen
  have a10 := cf_mvL (26 : Fin 42) 19 p.seedLen
  have a11 := cf_jobAsm p 34 B
  have a12 := cf_frmL 41 B [34, 20]
  simp only [Prog.CoinFree] at *
  simp [selQ, preP, brP, mainB, noJob, newV, tsP, knownV, appP, mkJob, Prog.coinFreeB, *]

theorem pcount_selQ (B : ℕ) :
    pcount (selQ p ell B) ≤ 200 * (B + p.seedLen + ell + (PRG.paramsWord p).length + 1) := by
  have g1 := pcount_geT (15 : Fin 42) 2 ell
  have g2 := pcount_geT (17 : Fin 42) 1 ell
  simp only [selQ, preP, brP, mainB, noJob, newV, tsP, knownV, appP, mkJob, pcount, pcount_mvL,
    pcount_takeL, pcount_dropL, pcount_zerosL, pcount_frmL, pcount_frmN, pcount_jobAsm,
    List.length_cons, List.length_nil]
  omega

/-- The word bound of the selection. -/
def BS : ℕ := 4 * (PRG.paramsWord p).length + 16 * p.seedLen + 4 * ell + 40 + Linfo p ell t1

/-- **The selection machine** (replaces `selM = randM …`). -/
noncomputable def selMP : Machine :=
  parseCM selIns (nCoins p) (selQ p ell (BS p ell t1)) (BS p ell t1) (Linfo p ell t1)

/-- **The law of the selection machine**: that of `selM` on the words `info` of the handler. -/
theorem run_selMP (C W F S V K LT EQ R : List Bool)
    (hlen : (encodeTuple [C, W, F, S, V, K, LT, EQ, R]).length ≤ Linfo p ell t1)
    (hC : C.length ≤ ell + 1) (hR : R.length ≤ 2 * p.seedLen) (hV : V.length ≤ 2 * p.seedLen)
    (hEQ : EQ.length ≤ 1) :
    (selMP p ell t1).run (encodeTuple [C, W, F, S, V, K, LT, EQ, R]) =
      (BitString.uniformList (nCoins p)).map (sF p ell (encodeTuple [C, W, F, S, V, K, LT, EQ, R])) := by
  rw [selMP, run_parseCM _ reserved_sel _ _ (lf_selQ p ell _) (cf_selQ p ell _) _ _ _ rfl (by
    intro w hw
    have h := hlen
    rw [GGM.length_encodeTuple'] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    unfold BS
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) hlen]
  apply Glue.map_congr_supp
  intro c hc
  have hcl := BitString.length_of_mem_support_uniformList hc
  exact run_selQ p ell _ C W F S V K LT EQ R c hcl hC hR hV hEQ (by unfold BS; omega)

end SelM

/-! ### The handler machine with polynomial-cost glue -/

section Mach

variable (p : PRG.Params) (ell t1 N : ℕ)

/-- **The closed handler machine** for the capacity `N` (`hmM` with `selMP`, `gstepMP`, `gfinMP`). -/
noncomputable def hmMP (G : Machine) : Machine :=
  (d1M p ell t1 N).andThenLin
    ((MLoop.loopMachine (selMP p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N)) (BB p ell t1 N) 1).andThenLin
      (MLoop.loopMachine (gsMP p ell G) (idM (BB p ell t1 N)) (idM (BB p ell t1 N)) (BB p ell t1 N) 1))

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

theorem run_hmMP_of (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen)
    (hn : p.outLen = p.seedLen + p.seedLen)
    (x info W I R CAP TB : List Bool)
    (hd1 : (d1M p ell t1 N).run x = PMF.pure (encodeTuple [info, encodeTuple [W, I, R, CAP, TB]]))
    (hinfo : info.length ≤ Linfo p ell t1)
    (hsel : (selMP p ell t1).run info =
      (BitString.uniformList (nCoins p)).map (sF p ell info))
    (hes : (encodeTuple [W, I, R, CAP, TB]).length ≤ encBound p ell t1 N)
    (hwf : ∀ c ∈ (BitString.uniformList (nCoins p)).support,
      (sT p ell info c).1.1.length = p.seedLen ∧ (sT p ell info c).1.2.1.length ≤ ell ∧
      ((sT p ell info c).1.2.2 = (sT p ell info c).1.1 ∨
        ((sT p ell info c).1.2.1 = [] ∧ (sT p ell info c).1.2.2 = [])) ∧
      (sT p ell info c).2.length ≤ 2 * entBound p ell + 1 ∧
      (encodeTuple [W, I, R, CAP, TB ++ (sT p ell info c).2]).length ≤ encBound p ell t1 N) :
    (hmMP p ell t1 N (g.machine PRG.Alg.gen)).run x =
      (BitString.uniformList (nCoins p)).map fun c =>
        encodeTuple [jres p.seedLen f (sT p ell info c).1.1 (sT p ell info c).1.2.1
          (sT p ell info c).1.2.2, encodeTuple [W, I, R, CAP, TB ++ (sT p ell info c).2]] := by
  have hBdef : BB p ell t1 N = 8 * (encBound p ell t1 N + Linfo p ell t1 + jobBound p ell + entBound p ell +
      ell + 10) := rfl
  rw [hmMP, Machine.run_andThenLin, hd1, PMF.pure_bind, Machine.run_andThenLin,
    show encodeTuple [info, encodeTuple [W, I, R, CAP, TB]] = MultiTapeTM.frame info ++ encodeTuple [encodeTuple [W, I, R, CAP, TB]] from rfl,
    run_loop1 _ _ _ _ _ _ (by
      rw [← Tape.Prog.encodeTuple_cons, length_two']; omega),
    hsel, PMF.bind_map, PMF.bind_bind, ← PMF.bind_pure_comp]
  simp only [PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  obtain ⟨ht, hz, ho, happ, hes'⟩ := hwf c hc
  set J := (sT p ell info c).1
  set app := (sT p ell info c).2
  have hjl : (jobW p J.1 J.2.1 J.2.2).length ≤ jobBound p ell :=
    length_jobW_le p ell _ _ _ ht hz (by rcases ho with h | ⟨-, h⟩ <;> rw [h] <;> simp [ht])
  simp only [Function.comp_apply, sF]
  rw [show MultiTapeTM.frame (encodeTuple [jobW p J.1 J.2.1 J.2.2, app]) ++ encodeTuple [encodeTuple [W, I, R, CAP, TB]] =
    encodeTuple [encodeTuple [jobW p J.1 J.2.1 J.2.2, app], encodeTuple [W, I, R, CAP, TB]] from rfl]
  rw [r1M, run_pM _ (lf_r1P _) (cf_r1P _)
    _ _ (by rw [length_two', length_two']; omega)]
  rw [run_r1P (BB p ell t1 N) _ _ W I R CAP TB (by rw [length_two']; omega) (by omega), PMF.pure_bind,
    run_idM _ _ (by rw [length_two']; omega), PMF.pure_bind,
    show encodeTuple [jobW p J.1 J.2.1 J.2.2, encodeTuple [W, I, R, CAP, TB ++ app]] =
      MultiTapeTM.frame (jobW p J.1 J.2.1 J.2.2) ++ encodeTuple [encodeTuple [W, I, R, CAP, TB ++ app]]
      from rfl,
    run_loop1 _ _ _ _ _ _ (by rw [← Tape.Prog.encodeTuple_cons, length_two']; omega),
    run_gsMP p ell g f hf hfl hn _ _ _ ht hz ho, PMF.pure_bind]
  have hjr : (jres p.seedLen f J.1 J.2.1 J.2.2).length ≤ p.seedLen := by
    unfold jres
    split_ifs
    · rcases ho with h | ⟨-, h⟩ <;> rw [h] <;> simp [ht]
    · rw [length_gstar p.seedLen f (fun s hs => (hfl s hs).trans hn) _ _ ht]
  have hjB : jobBound p ell ≥ 2 * p.seedLen := by unfold jobBound; omega
  rw [run_idM _ _ (by rw [← Tape.Prog.encodeTuple_cons, length_two']; omega), PMF.pure_bind,
    run_idM _ _ (by rw [← Tape.Prog.encodeTuple_cons, length_two']; omega)]
  rfl


end Mach

section Law

variable (p : PRG.Params) (ell t1 N : ℕ) (g : Impl PRG.sig) (f : List Bool → List Bool)

theorem run_hmMP (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen)
    (hn : p.outLen = p.seedLen + p.seedLen) (C : List Bool) (st : RSt) (hC : C.length ≤ ell + 1)
    (hs : Good p ell t1 N st) :
    (hmMP p ell t1 N (g.machine PRG.Alg.gen)).run (encodeTuple [C, encRSt st]) =
      (hO p.seedLen f ell (0, C) st).map (fun y => encodeTuple [y.1, encRSt y.2]) := by
  have hfl' : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen :=
    fun s h => (hfl s h).trans hn
  have hs0 := hs
  obtain ⟨hw, hi, hr, hc, hT, he⟩ := hs
  set W := List.replicate st.w true
  set I := List.replicate st.i true
  set CAP := List.replicate st.cap true
  set info := infoOf (ell + 1) C W I st.r CAP st.T with hinfo
  have hes : (encodeTuple [W, I, st.r, CAP, encodeTuple (st.T.map encE)]).length ≤
      encBound p ell t1 N := length_encRSt_le p ell t1 N st hs0
  have hEnt : ∀ e ∈ st.T, EntOK (entBound p ell + 1) e := by
    intro e hm
    obtain ⟨h1, h2⟩ := he e hm
    have := length_encE_le p ell e (h1.trans_le (lev_le ell st)) (by rw [h2]; split_ifs <;> omega)
    unfold EntOK; omega
  have hinfoL : info.length ≤ Linfo p ell t1 := length_infoOf_le p ell t1 N C st hC hs0
  have hselM : (selMP p ell t1).run info =
      (BitString.uniformList (nCoins p)).map (sF p ell info) := by
    have hL := hinfoL
    rw [hinfo, infoOf] at hL ⊢
    refine run_selMP p ell t1 _ _ _ _ _ _ _ _ _ hL hC (by rw [hr]; omega) ?_ (by simp)
    rcases h : lookV st.T (nodeOf (ell + 1) C W) with _ | v
    · simp
    · have hv := (he _ (lookV_mem h)).2
      simp only at hv ⊢
      rw [hv]; split_ifs <;> omega
  have hBdef : BB p ell t1 N = 8 * (encBound p ell t1 N + Linfo p ell t1 + jobBound p ell +
      entBound p ell + ell + 10) := rfl
  have hd1 : (d1M p ell t1 N).run (encodeTuple [C, encRSt st]) =
      PMF.pure (encodeTuple [info, encodeTuple [W, I, st.r, CAP, encodeTuple (st.T.map encE)]]) := by
    rw [d1M, run_pM _ (lf_d1P _ _ _ _) (cf_d1P _ _ _ _) _ _ (by
      rw [length_two']; exact (show 2 * C.length + 2 * (encodeTuple [W, I, st.r, CAP,
        encodeTuple (st.T.map encE)]).length + 2 ≤ _ by omega))]
    congr 1
    exact run_d1P _ _ _ _ C W I st.r CAP st.T (by omega) (by omega) (by omega) hEnt hT
      (by rw [← hinfo]; omega)
  have hdl : ∀ x : ℕ, x = st.T.length → (List.replicate x true = I ↔ x = st.i) := by
    intro x _; constructor
    · intro h; have := congrArg List.length h; simpa [I] using this
    · intro h; rw [h]
  have hm0 : ∀ c ∈ (BitString.uniformList (nCoins p)).support, c.length = nCoins p :=
    fun c hc => BitString.length_of_mem_support_uniformList hc
  have hTB : ∀ app : List Bool, encodeTuple [W, I, st.r, CAP, encodeTuple (st.T.map encE) ++ app] =
      encodeTuple [W, I, st.r, CAP, encodeTuple (st.T.map encE) ++ app] := fun _ => rfl
  by_cases hCl : C.length = ell
  · have hnode : nodeOf (ell + 1) C W = C.take (lev ell st) := by
      rw [nodeOf, lev_eq_min]; simp only [W, List.length_replicate]
      exact take_min_succ ell C _ hCl
    have hj : min ell W.length = lev ell st := by simp [W, lev_eq_min]
    rcases hlk : lookV st.T (C.take (lev ell st)) with _ | v
    · by_cases hcap : st.T.length < st.cap
      · -- a new node
        have hco : List.drop st.T.length CAP ≠ [] := by simp [CAP]; omega
        have hsT : ∀ c, sT p ell info c = (mkJobT p (lev ell st) (selC ell st.w
            (fl (List.drop st.T.length I ≠ [])) [decide (List.replicate st.T.length true = I)] st.r
            (c.take p.seedLen) (c.drop p.seedLen)) C,
            MultiTapeTM.frame (encE (C.take (lev ell st), selC ell st.w
              (fl (List.drop st.T.length I ≠ [])) [decide (List.replicate st.T.length true = I)] st.r
              (c.take p.seedLen) (c.drop p.seedLen)))) := by
          intro c
          simp only [sT, hinfo, infoOf, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ,
            hnode, hlk, hCl, hj, ne_eq, not_true_eq_false, if_false, fl, hco, not_false_eq_true,
            if_true, List.cons_ne_nil, W, List.length_replicate, (lev_eq_min ell st).symm]
        have hlt : fl (List.drop st.T.length I ≠ []) ≠ [] ↔ st.T.length < st.i := by
          simp [fl, I]; omega
        have heq : [decide (List.replicate st.T.length true = I)] = [true] ↔ st.T.length = st.i := by
          simp [hdl st.T.length rfl]
        have hsel := map_selC p ell st st.T.length _ _ hlt heq
        have hsupp : ∀ c ∈ (BitString.uniformList (nCoins p)).support,
            selC ell st.w (fl (List.drop st.T.length I ≠ [])) [decide (List.replicate st.T.length true = I)]
              st.r (c.take p.seedLen) (c.drop p.seedLen) ∈ (selV p.seedLen ell st st.T.length).support := by
          intro c hc
          rw [← hsel]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨c, hc, rfl⟩
        have hGood' : ∀ v ∈ (selV p.seedLen ell st st.T.length).support,
            Good p ell t1 N { st with T := st.T ++ [(C.take (lev ell st), v)] } := by
          intro v hv
          have hy : (ansV p.seedLen f (lev ell st) v C,
              { st with T := st.T ++ [(C.take (lev ell st), v)] }) ∈
              (hO p.seedLen f ell (0, C) st).support := by
            unfold hO
            simp only [hCl, if_true, hlk, if_pos hcap]
            exact (PMF.mem_support_map_iff _ _ _).mpr ⟨v, hv, rfl⟩
          exact (hO_good p ell t1 N f hfl' (0, C) st hs0 _ hy).1
        rw [run_hmMP_of p ell t1 N g f hf hfl hn _ info W I st.r CAP _ hd1 hinfoL hselM hes (by
          intro c hc
          rw [hsT c]
          have hv := selV_len p.seedLen ell st (by omega) st.T.length _ (hsupp c hc)
          obtain ⟨a1, a2, a3⟩ := wf_mkJobT p ell hn (lev ell st) _ C hv hCl
          refine ⟨a1, a2, Or.inl a3, ?_, ?_⟩
          · simp only [Tape.Prog.length_frame]
            have := length_encE_le p ell (C.take (lev ell st), selC ell st.w
              (fl (List.drop st.T.length I ≠ [])) [decide (List.replicate st.T.length true = I)] st.r
              (c.take p.seedLen) (c.drop p.seedLen)) (by simp; exact Or.inl (lev_le ell st))
              (by simp only at hv ⊢; rw [hv]; split_ifs <;> omega)
            omega
          · have := length_encRSt_le p ell t1 N _ (hGood' _ (hsupp c hc))
            simp only [encRSt, List.map_append, List.map_cons, List.map_nil, encodeTuple_append',
              encodeTuple_single] at this
            exact this)]
        simp only [hsT]
        unfold hO
        simp only [hCl, if_true, hlk, if_pos hcap, PMF.map_comp]
        rw [← hsel, PMF.map_comp]
        congr 1
        funext c
        simp only [Function.comp_apply, jres_mkJobT]
        congr 2
        simp only [encRSt, List.map_append, List.map_cons, List.map_nil, encodeTuple_append',
          encodeTuple_single]
        rfl
      · -- the capacity is reached
        have hco : List.drop st.T.length CAP = [] := by simp [CAP]; omega
        have hsT : ∀ c, sT p ell info c = (noJobT p, []) := by
          intro c
          simp only [sT, hinfo, infoOf, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ,
            hnode, hlk, hCl, ne_eq, not_true_eq_false, if_false, fl, hco, if_true]
        rw [run_hmMP_of p ell t1 N g f hf hfl hn _ info W I st.r CAP _ hd1 hinfoL hselM hes (by
          intro c hc; rw [hsT c]
          exact ⟨by simp [noJobT], by simp [noJobT], Or.inr ⟨rfl, rfl⟩, by simp, by simpa using hes⟩)]
        simp only [hsT]
        unfold hO
        simp only [hCl, if_true, hlk, if_neg hcap, PMF.pure_map]
        show PMF.map (Function.const _ _) _ = _
        rw [PMF.map_const, List.append_nil]
        rfl
    · -- a known node
      have hsT : ∀ c, sT p ell info c = (mkJobT p (lev ell st) v C, []) := by
        intro c
        simp only [sT, hinfo, infoOf, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ,
          hnode, hlk, hCl, hj, ne_eq, not_true_eq_false, if_false, List.cons_ne_nil,
          not_false_eq_true, if_true, List.headD_cons]
      have hv := (he _ (lookV_mem hlk)).2
      obtain ⟨a1, a2, a3⟩ := wf_mkJobT p ell hn (lev ell st) v C hv hCl
      rw [run_hmMP_of p ell t1 N g f hf hfl hn _ info W I st.r CAP _ hd1 hinfoL hselM hes (by
        intro c hc; rw [hsT c]
        exact ⟨a1, a2, Or.inl a3, by simp, by simpa using hes⟩)]
      simp only [hsT]
      unfold hO
      simp only [hCl, if_true, hlk, PMF.pure_map]
      show PMF.map (Function.const _ _) _ = _
      rw [PMF.map_const, jres_mkJobT, List.append_nil]
      rfl
  · have hsT : ∀ c, sT p ell info c = (noJobT p, []) := by
      intro c
      simp only [sT, hinfo, infoOf, decL_encodeTuple, List.getD_cons_zero, hCl, ne_eq,
        not_false_eq_true, if_true]
    rw [run_hmMP_of p ell t1 N g f hf hfl hn _ info W I st.r CAP _ hd1 hinfoL hselM hes (by
      intro c hc; rw [hsT c]
      exact ⟨by simp [noJobT], by simp [noJobT], Or.inr ⟨rfl, rfl⟩, by simp, by simpa using hes⟩)]
    simp only [hsT]
    unfold hO
    simp only [hCl, if_false, PMF.pure_map]
    show PMF.map (Function.const _ _) _ = _
    rw [PMF.map_const, List.append_nil]
    rfl


end Law

section Spec

variable (p : PRG.Params) (ell t1 : ℕ)

theorem cost_gsMP_le (G : Machine) :
    (gsMP p ell G).cost ≤ MLoop.loopC (gstepMP p ell) (gfinMP p ell) (jobBound p ell) (gK p ell) *
      G.cost ^ 6 :=
  MLoop.cost_loopMachine_le_pow G _ _ _ _

/-- The constant of the first loop (with the selection machine `selMP`). -/
noncomputable def c5P : ℕ := c4 p ell t1 * (selMP p ell t1).cost ^ 6
/-- The constant of the `G*` machine. -/
noncomputable def c6P : ℕ := MLoop.loopC (gstepMP p ell) (gfinMP p ell) (jobBound p ell) (gK p ell)

/-- **The cost constant of the handler machine.** -/
noncomputable def hmCP : ℕ :=
  500000 * c1 p ell t1 * (500000 * c5P p ell t1 * (c7 p ell t1 * c6P p ell ^ 6))

variable (N : ℕ)

/-- **The cost of the handler machine**: `≤ hmCP · (cost(G) · (N + 1))^70`. -/
theorem cost_hmMP_le (G : Machine) :
    (hmMP p ell t1 N G).cost ≤ hmCP p ell t1 * (G.cost * (N + 1)) ^ 70 := by
  set X := N + 1 with hXd
  have hX : 1 ≤ X := by omega
  have hG := G.one_le_cost
  have hB : BB p ell t1 N ≤ kB p ell t1 * X := BB_le p ell t1 N
  have h1 : (d1M p ell t1 N).cost ≤ c1 p ell t1 * X ^ 2 := cost_d1M_le p ell t1 N
  have h2 : (r1M p ell t1 N).cost ≤ c2 p ell t1 * X ^ 2 := cost_r1M_le p ell t1 N
  have h3 : (idM (BB p ell t1 N)).cost ≤ c3 p ell t1 * X ^ 2 := cost_idBB_le p ell t1 N
  have hX2 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  have hX2' : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hBX : kB p ell t1 * X ≤ kB p ell t1 * X ^ 2 := Nat.mul_le_mul_left _ hX2
  -- the first loop
  have hL1 : (MLoop.loopMachine (selMP p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N))
      (BB p ell t1 N) 1).cost ≤ c5P p ell t1 * X ^ 16 := by
    have a := MLoop.cost_loopMachine_le_pow (selMP p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N))
      (BB p ell t1 N) 1
    have b := loopC_le (r1M p ell t1 N) (idM (BB p ell t1 N)) (BB p ell t1 N) 1
    have c : BB p ell t1 N + 1 + (r1M p ell t1 N).cost + (idM (BB p ell t1 N)).cost + 1 ≤
        (kB p ell t1 + 2 + c2 p ell t1 + c3 p ell t1) * X ^ 2 := by
      have e : (kB p ell t1 + 2 + c2 p ell t1 + c3 p ell t1) * X ^ 2 =
          kB p ell t1 * X ^ 2 + 2 * X ^ 2 + c2 p ell t1 * X ^ 2 + c3 p ell t1 * X ^ 2 := by ring
      omega
    have d : MLoop.loopC (r1M p ell t1 N) (idM (BB p ell t1 N)) (BB p ell t1 N) 1 ≤
        c4 p ell t1 * X ^ 16 := by
      calc _ ≤ KL * (BB p ell t1 N + 1 + (r1M p ell t1 N).cost + (idM (BB p ell t1 N)).cost + 1) ^ 8 := b
        _ ≤ KL * ((kB p ell t1 + 2 + c2 p ell t1 + c3 p ell t1) * X ^ 2) ^ 8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 8)
        _ = c4 p ell t1 * X ^ 16 := by rw [mul_pow, ← pow_mul, ← mul_assoc]; rfl
    calc _ ≤ _ := a
      _ ≤ c4 p ell t1 * X ^ 16 * (selMP p ell t1).cost ^ 6 := Nat.mul_le_mul_right _ d
      _ = c5P p ell t1 * X ^ 16 := by unfold c5P; ring
  -- the second loop
  have hL2 : (MLoop.loopMachine (gsMP p ell G) (idM (BB p ell t1 N)) (idM (BB p ell t1 N))
      (BB p ell t1 N) 1).cost ≤ c7 p ell t1 * X ^ 16 * (c6P p ell * G.cost ^ 6) ^ 6 := by
    have a := MLoop.cost_loopMachine_le_pow (gsMP p ell G) (idM (BB p ell t1 N))
      (idM (BB p ell t1 N)) (BB p ell t1 N) 1
    have b := loopC_le (idM (BB p ell t1 N)) (idM (BB p ell t1 N)) (BB p ell t1 N) 1
    have c : BB p ell t1 N + 1 + (idM (BB p ell t1 N)).cost + (idM (BB p ell t1 N)).cost + 1 ≤
        (kB p ell t1 + 2 + 2 * c3 p ell t1) * X ^ 2 := by
      have e : (kB p ell t1 + 2 + 2 * c3 p ell t1) * X ^ 2 =
          kB p ell t1 * X ^ 2 + 2 * X ^ 2 + 2 * (c3 p ell t1 * X ^ 2) := by ring
      omega
    have d : MLoop.loopC (idM (BB p ell t1 N)) (idM (BB p ell t1 N)) (BB p ell t1 N) 1 ≤
        c7 p ell t1 * X ^ 16 := by
      calc _ ≤ _ := b
        _ ≤ KL * ((kB p ell t1 + 2 + 2 * c3 p ell t1) * X ^ 2) ^ 8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c 8)
        _ = c7 p ell t1 * X ^ 16 := by rw [mul_pow, ← pow_mul, ← mul_assoc]; rfl
    have e := cost_gsMP_le p ell G
    calc _ ≤ _ := a
      _ ≤ c7 p ell t1 * X ^ 16 * (c6P p ell * G.cost ^ 6) ^ 6 :=
        Nat.mul_le_mul d (Nat.pow_le_pow_left e 6)
  have hAll := Machine.cost_andThenLin_le_mul (d1M p ell t1 N)
    ((MLoop.loopMachine (selMP p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N)) (BB p ell t1 N) 1).andThenLin
      (MLoop.loopMachine (gsMP p ell G) (idM (BB p ell t1 N)) (idM (BB p ell t1 N)) (BB p ell t1 N) 1))
  have hIn := Machine.cost_andThenLin_le_mul
    (MLoop.loopMachine (selMP p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N)) (BB p ell t1 N) 1)
    (MLoop.loopMachine (gsMP p ell G) (idM (BB p ell t1 N)) (idM (BB p ell t1 N)) (BB p ell t1 N) 1)
  have hXY : X ≤ G.cost * X := Nat.le_mul_of_pos_left _ hG
  have hGY : G.cost ≤ G.cost * X := Nat.le_mul_of_pos_right _ hX
  have hInner := hIn.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hL1) hL2)
  have hTot := hAll.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 h1) hInner)
  unfold hmMP
  calc _ ≤ _ := hTot
    _ = hmCP p ell t1 * (X ^ 34 * G.cost ^ 36) := by unfold hmCP; ring
    _ ≤ hmCP p ell t1 * ((G.cost * X) ^ 34 * (G.cost * X) ^ 36) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hXY 34)
          (Nat.pow_le_pow_left hGY 36))
    _ = hmCP p ell t1 * (G.cost * X) ^ 70 := by ring

/-- **The closed handler machine** (`GGM.HandlerMachineSpec`) with the constants `hmCP` and `70`. -/
theorem handlerMachine_mainP (hn : p.outLen = 2 * p.seedLen) :
    GGM.HandlerMachineSpec p ell t1 (hmCP p ell t1) 70 := by
  intro g f hf hfl N
  have hn' : p.outLen = p.seedLen + p.seedLen := by omega
  refine ⟨hmMP p ell t1 N (g.machine PRG.Alg.gen), fun C st hC hs =>
    run_hmMP p ell t1 N g f hf hfl hn' C st hC hs, ?_⟩
  exact cost_hmMP_le p ell t1 N (g.machine PRG.Alg.gen)

end Spec


section Uniform

open Foundations.HashSignU Foundations.GGMU

variable (p : PRG.Params) (ell t1 : ℕ)

/-- Polynomial bound obtained by counting the selection program's primitives. -/
def selB : ℕ :=
  KM * (Linfo p ell t1 + 9 * (8 * BS p ell t1 + 2) + 3 * nCoins p +
    200 * (BS p ell t1 + p.seedLen + ell + (PRG.paramsWord p).length + 1) + 3) ^ 2

theorem cost_selMP_le : (selMP p ell t1).cost ≤ selB p ell t1 := by
  have h := cost_parseCM_le selIns (nCoins p) (lf_selQ p ell (BS p ell t1)) (BS p ell t1)
    (Linfo p ell t1)
  have hp := pcount_selQ p ell (BS p ell t1)
  refine h.trans ?_
  unfold selB
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [selIns, List.length_cons, List.length_nil]
  omega

/-- Polynomial bound for one generator step. -/
def gsB : ℕ :=
  KM * (gstepBound p ell + 4 * (8 * gB p ell + 2) +
    (8 * gB p ell + 2 + 3 * p.seedLen + 10 + ((PRG.paramsWord p).length + 6 * (5 * gB p ell + 2) + 5))
      + 2) ^ 2

theorem cost_gstepMP_le : (gstepMP p ell).cost ≤ gsB p ell := by
  have h := cost_parseM_le [1, 2, 3, 4] (lf_gstepQ p (gB p ell)) (gB p ell) (gstepBound p ell)
  have hp := pcount_gstepQ p (gB p ell)
  rw [pcount_jobAsm] at hp
  refine h.trans ?_
  unfold gsB
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [List.length_cons, List.length_nil]
  omega

/-- Polynomial bound for extracting the result of a job. -/
def gfB : ℕ := KM * (jobBound p ell + 4 * (8 * (jobBound p ell + 1) + 2) + 1 + 2) ^ 2

theorem cost_gfinMP_le : (gfinMP p ell).cost ≤ gfB p ell := by
  have h := cost_parseM_le [1, 2, 3, 4] (Q := .prim (.copy 41 4)) trivial (jobBound p ell + 1)
    (jobBound p ell)
  refine h.trans (le_of_eq ?_)
  simp [gfB, pcount]

theorem c6P_le : c6P p ell ≤ KL * (jobBound p ell + ell + gsB p ell + gfB p ell + 1) ^ 8 := by
  have h := loopC_le (gstepMP p ell) (gfinMP p ell) (jobBound p ell) (gK p ell)
  have h1 := cost_gstepMP_le p ell
  have h2 := cost_gfinMP_le p ell
  have h3 : gK p ell ≤ ell := by unfold gK; split_ifs <;> omega
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8))

/-- Bound on the coefficient of the composed handler. -/
def hmB : ℕ :=
  500000 * c1 p ell t1 * (500000 * (c4 p ell t1 * selB p ell t1 ^ 6) *
    (c7 p ell t1 * (KL * (jobBound p ell + ell + gsB p ell + gfB p ell + 1) ^ 8) ^ 6))

theorem hmCP_le_hmB : hmCP p ell t1 ≤ hmB p ell t1 := by
  unfold hmCP hmB c5P
  have h5 := Nat.pow_le_pow_left (cost_selMP_le p ell t1) 6
  have h6 := Nat.pow_le_pow_left (c6P_le p ell) 6
  gcongr

private theorem joint_cost_bound : ∃ K D : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ),
    hmB p ell t1 + selB p ell t1 + gsB p ell + gfB p ell ≤ K * sizeK p ell t1 ^ D := by
  apply Exists.intro; apply Exists.intro
  intro p ell t1
  have hS := one_le_sizeK p ell t1
  have h1 := seedLen_le p ell t1
  have h2 := ell_le p ell t1
  have h3 := two_t1_le p ell t1
  have h4 : (PRG.paramsWord p).length ≤ 1 * sizeK p ell t1 ^ 1 := by
    unfold sizeK; rw [pow_one]; generalize 2 ^ t1 = z; omega
  have h5 : p.outLen ≤ 1 * sizeK p ell t1 ^ 1 := by
    have := len_pw p; unfold sizeK; rw [pow_one]; generalize 2 ^ t1 = z at *; omega
  unfold hmB c1 c4 c7 c2 c3 kD kR kB cEn selB gsB gfB BS gB Linfo nCoins jobBound gstepBound
    entBound
  repeat' (first | with_reducible assumption | with_reducible exact pv |
    with_reducible apply pb_pow | with_reducible apply pb_mul | with_reducible apply pb_add hS |
    exact pc _)

/-- The three glue machines together have polynomial cost with one pair of absolute constants. -/
theorem glue_cost_uniform : ∃ K D : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ),
    (selMP p ell t1).cost + (gstepMP p ell).cost + (gfinMP p ell).cost ≤
      K * sizeK p ell t1 ^ D := by
  obtain ⟨K, D, h⟩ := joint_cost_bound
  refine ⟨K, D, fun p ell t1 => le_trans ?_ (h p ell t1)⟩
  have := cost_selMP_le p ell t1
  have := cost_gstepMP_le p ell
  have := cost_gfinMP_le p ell
  omega

/-- The handler cost coefficient has an absolute polynomial bound. -/
theorem hmCP_uniform : ∃ K D : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ),
    hmCP p ell t1 ≤ K * sizeK p ell t1 ^ D := by
  obtain ⟨K, D, h⟩ := joint_cost_bound
  refine ⟨K, D, fun p ell t1 => (hmCP_le_hmB p ell t1).trans (le_trans ?_ (h p ell t1))⟩
  omega

/-- **The closed handler machines with a uniform constant** (`GGM.HandlerMachineSpec`). -/
theorem handlerMachine_uniform : ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ),
    p.outLen = 2 * p.seedLen →
      GGM.HandlerMachineSpec p ell t1 (c * ((PRG.paramsWord p).length + ell + 2 ^ t1 + 1) ^ D) d := by
  obtain ⟨K, D, hK⟩ := hmCP_uniform
  exact ⟨K, D, 70, fun p ell t1 hn =>
    handlerMachineSpec_mono (handlerMachine_mainP p ell t1 hn) (hK p ell t1)⟩

end Uniform

end Foundations.GGMGP
