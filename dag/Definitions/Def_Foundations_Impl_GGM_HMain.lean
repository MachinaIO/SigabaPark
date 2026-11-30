import Definitions.Def_Foundations_Impl_GGM_HMTable

/-!
# The GGM handler machine (Theorem 4.10), part 3: the machine and its law

The closed machine of `GGM.HandlerMachineSpec` (`Def_Foundations_Impl_GGM_Handler`), per capacity
`N`:

  `hmM = d1M ⨟ (loopMachine S r1M id B 1 ⨟ loopMachine (gsM G) id id B 1)` (`Machine.andThenLin`)

* `d1M` (the table program `d1P`, `Def_Foundations_Impl_GGM_HMTable`): `⟨C, es⟩ ↦ ⟨info, es⟩`;
* one round of `MLoop.loopMachine`: the **fixed randomized machine** `S = randM` (`3n` fair coins)
  on the bounded word `info` computes the job word and the bits `app` to append to the table
  (`sF`: the selection of `selV` and the normalization of `ansV`), then the assembly program
  `r1P` gives `⟨job, es'⟩` (`es'` the encoded new state);
* one round with the `G*` machine `gsM` (`Def_Foundations_Impl_GGM_HMGstar`) on the job: the
  output `⟨answer, es'⟩`.

`run_hmM`: the law of `hO` on `encodeTuple [C, encRSt st]`; `cost_hmM_le`: polynomial in
`cost(G) · (N + 1)`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.GGMHM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.GGM Foundations.Glue
open Foundations.ElGamalM Foundations.EtMR Foundations.PRGPar Foundations.MRoutine

/-! ### One round of the loop machine -/

theorem run_loop1 (M R Q : Machine) (N : ℕ) (u rest : List Bool)
    (hN : (MultiTapeTM.frame u ++ rest).length ≤ N) :
    (MLoop.loopMachine M R Q N 1).run (MultiTapeTM.frame u ++ rest) =
      ((M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)).bind Q.run := by
  have h := MLoop.run_loopMachine (M := M) (R := R) (Q := Q)
    (fun _ => (M.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest))
    (fun j y => (j = 1 ∧ y = MultiTapeTM.frame u ++ rest) ∨ j = 0)
    (fun j y hy => by
      rcases hy with ⟨-, rfl⟩ | h
      · exact ⟨u, rest, rfl, rfl⟩
      · omega)
    (fun j y hy z _ => by
      rcases hy with ⟨h, -⟩ | h
      · right; omega
      · omega)
    N 1 _ (Or.inl ⟨rfl, rfl⟩) hN
  rw [h]
  simp only [Iterate.kpow]
  rw [PMF.bind_pure]

/-! ### The selection -/

section Sel

variable (p : PRG.Params) (ell : ℕ)

/-- The job (`t`, `z`, `o`) of a value `v` at level `j` on the query `x` (`ansV` normalized). -/
def mkJobT (j : ℕ) (v : Bool × List Bool) (x : List Bool) : List Bool × List Bool × List Bool :=
  if v.1 then (v.2, x.drop j, v.2)
  else (halfW p.seedLen (x.getD j false) v.2, x.drop (j + 1), halfW p.seedLen (x.getD j false) v.2)

/-- The job of the empty answer. -/
def noJobT : List Bool × List Bool × List Bool := (List.replicate p.seedLen false, [], [])

/-- The value of a new node (`selV`) from the flags and the coins. -/
def selC (w : ℕ) (lt eq R s pr : List Bool) : Bool × List Bool :=
  if ell ≤ w then (true, s) else if lt ≠ [] then (false, pr) else if eq = [true] then (false, R)
  else (true, s)

/-- **The selection**: from `info` and the coins, the job and the bits appended to the table. -/
noncomputable def sT (info coins : List Bool) :
    (List Bool × List Bool × List Bool) × List Bool :=
  let l := decL info
  let C := l.getD 0 []
  let W := l.getD 1 []
  let j := min ell W.length
  if C.length ≠ ell then (noJobT p, [])
  else if l.getD 2 [] ≠ [] then (mkJobT p j ((l.getD 3 []).headD false, l.getD 4 []) C, [])
  else if l.getD 5 [] = [] then (noJobT p, [])
  else
    (mkJobT p j (selC ell W.length (l.getD 6 []) (l.getD 7 []) (l.getD 8 [])
        (coins.take p.seedLen) (coins.drop p.seedLen)) C,
      MultiTapeTM.frame (encE (C.take j, selC ell W.length (l.getD 6 []) (l.getD 7 [])
        (l.getD 8 []) (coins.take p.seedLen) (coins.drop p.seedLen))))

/-- The word computed by the randomized machine. -/
noncomputable def sF (info coins : List Bool) : List Bool :=
  encodeTuple [jobW p (sT p ell info coins).1.1 (sT p ell info coins).1.2.1
    (sT p ell info coins).1.2.2, (sT p ell info coins).2]

/-- The number of coins. -/
def nCoins : ℕ := p.seedLen + (p.seedLen + p.seedLen)

end Sel

/-! ### The machine -/

theorem lf_r1P (B : ℕ) : (r1P B).LoopFree :=
  ⟨⟨lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _,
    lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _⟩, lf_appL _, lf_frmL _ _ _,
    lf_frmL _ _ _⟩

theorem cf_r1P (B : ℕ) : (r1P B).CoinFree := by
  have := cf_appL B
  have := cf_frmL 11 B [5, 6, 7, 9, 10]
  have := cf_frmL 41 B [3, 11]
  have a1 := cf_rdN (1 : Fin 42) 0 8 B
  have a2 := cf_rdN (2 : Fin 42) 0 8 B
  have a3 := cf_rdN (3 : Fin 42) 1 8 B
  have a4 := cf_rdN (4 : Fin 42) 1 8 B
  have a5 := cf_rdN (5 : Fin 42) 2 8 B
  have a6 := cf_rdN (6 : Fin 42) 2 8 B
  have a7 := cf_rdN (7 : Fin 42) 2 8 B
  have a9 := cf_rdN (9 : Fin 42) 2 8 B
  have a10 := cf_rdN (10 : Fin 42) 2 8 B
  simp only [Prog.CoinFree] at *
  simp [r1P, rA, Prog.coinFreeB, *]

section Mach

variable (p : PRG.Params) (ell t1 N : ℕ)

/-- The bound on `info`. -/
def Linfo : ℕ := 2 * ell + 2 * 2 ^ t1 + 8 * p.seedLen + 40

/-- The bound on the words of the programs. -/
def BB : ℕ := 8 * (encBound p ell t1 N + Linfo p ell t1 + jobBound p ell + entBound p ell + ell + 10)

/-- The table machine. -/
noncomputable def d1M : Machine :=
  pM (d1P (BB p ell t1 N) (entBound p ell + 1) N (ell + 1)) (BB p ell t1 N)

/-- The assembly machine. -/
noncomputable def r1M : Machine := pM (r1P (BB p ell t1 N)) (BB p ell t1 N)

/-- The fixed randomized machine of the selection. -/
noncomputable def selM : Machine := randM (Linfo p ell t1) (nCoins p) (sF p ell) []

/-- **The closed handler machine** for the capacity `N`. -/
noncomputable def hmM (G : Machine) : Machine :=
  (d1M p ell t1 N).andThenLin
    ((MLoop.loopMachine (selM p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N)) (BB p ell t1 N) 1).andThenLin
      (MLoop.loopMachine (gsM p ell G) (idM (BB p ell t1 N)) (idM (BB p ell t1 N)) (BB p ell t1 N) 1))

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

theorem length_two' (a b : List Bool) : (encodeTuple [a, b]).length = 2 * a.length + 2 * b.length + 2 := by
  rw [GGM.length_encodeTuple']; simp; ring

/-- **The composition**: from the output `⟨info, es⟩` of the table machine, the law over the
coins of `⟨G*(job), es'⟩`. -/
theorem run_hmM_of (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen)
    (hn : p.outLen = p.seedLen + p.seedLen)
    (x info W I R CAP TB : List Bool)
    (hd1 : (d1M p ell t1 N).run x = PMF.pure (encodeTuple [info, encodeTuple [W, I, R, CAP, TB]]))
    (hinfo : info.length ≤ Linfo p ell t1)
    (hes : (encodeTuple [W, I, R, CAP, TB]).length ≤ encBound p ell t1 N)
    (hwf : ∀ c ∈ (BitString.uniformList (nCoins p)).support,
      (sT p ell info c).1.1.length = p.seedLen ∧ (sT p ell info c).1.2.1.length ≤ ell ∧
      ((sT p ell info c).1.2.2 = (sT p ell info c).1.1 ∨
        ((sT p ell info c).1.2.1 = [] ∧ (sT p ell info c).1.2.2 = [])) ∧
      (sT p ell info c).2.length ≤ 2 * entBound p ell + 1 ∧
      (encodeTuple [W, I, R, CAP, TB ++ (sT p ell info c).2]).length ≤ encBound p ell t1 N) :
    (hmM p ell t1 N (g.machine PRG.Alg.gen)).run x =
      (BitString.uniformList (nCoins p)).map fun c =>
        encodeTuple [jres p.seedLen f (sT p ell info c).1.1 (sT p ell info c).1.2.1
          (sT p ell info c).1.2.2, encodeTuple [W, I, R, CAP, TB ++ (sT p ell info c).2]] := by
  have hBdef : BB p ell t1 N = 8 * (encBound p ell t1 N + Linfo p ell t1 + jobBound p ell + entBound p ell +
      ell + 10) := rfl
  rw [hmM, Machine.run_andThenLin, hd1, PMF.pure_bind, Machine.run_andThenLin,
    show encodeTuple [info, encodeTuple [W, I, R, CAP, TB]] = MultiTapeTM.frame info ++ encodeTuple [encodeTuple [W, I, R, CAP, TB]] from rfl,
    run_loop1 _ _ _ _ _ _ (by
      rw [← Tape.Prog.encodeTuple_cons, length_two']; omega),
    selM, run_randM _ _ hinfo, PMF.bind_map, PMF.bind_bind, ← PMF.bind_pure_comp]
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
    run_gsM p ell g f hf hfl hn _ _ _ ht hz ho, PMF.pure_bind]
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

/-! ### The law of `hO` -/

section Law

variable (p : PRG.Params) (ell t1 N : ℕ) (g : Impl PRG.sig) (f : List Bool → List Bool)

theorem jres_mkJobT (j : ℕ) (v : Bool × List Bool) (x : List Bool) :
    jres p.seedLen f (mkJobT p j v x).1 (mkJobT p j v x).2.1 (mkJobT p j v x).2.2 =
      ansV p.seedLen f j v x := by
  unfold mkJobT ansV ansP jres
  rcases v with ⟨b, w⟩
  cases b <;> simp only [if_true, Bool.false_eq_true, if_false] <;> split_ifs with h <;>
    first | rfl | (rw [h]; rfl)

theorem wf_mkJobT (hn : p.outLen = p.seedLen + p.seedLen) (j : ℕ) (v : Bool × List Bool)
    (x : List Bool) (hv : v.2.length = if v.1 then p.seedLen else p.seedLen + p.seedLen)
    (hx : x.length = ell) :
    (mkJobT p j v x).1.length = p.seedLen ∧ (mkJobT p j v x).2.1.length ≤ ell ∧
      (mkJobT p j v x).2.2 = (mkJobT p j v x).1 := by
  unfold mkJobT
  rcases v with ⟨b, w⟩
  cases b
  · simp only [Bool.false_eq_true, if_false] at hv ⊢
    refine ⟨length_halfW _ _ _ hv, by simp; omega, trivial⟩
  · simp only [if_true] at hv ⊢
    exact ⟨hv, by simp; omega, trivial⟩

theorem encodeTuple_append' (xs ys : List (List Bool)) :
    encodeTuple (xs ++ ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, encodeTuple_cons, encodeTuple_cons, ih, List.append_assoc]

theorem map_take_uniform (a b : ℕ) {β : Type} (h : List Bool → β) :
    (BitString.uniformList (a + b)).map (fun c => h (c.take a)) = (BitString.uniformList a).map h := by
  rw [BitString.uniformList_add, PMF.map_bind, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  have hl := BitString.length_of_mem_support_uniformList hx
  rw [PMF.map_comp]
  have : ((fun c => h (c.take a)) ∘ fun y => x ++ y) = fun _ => h x := by
    funext y; simp [Function.comp_apply, List.take_left' hl]
  rw [this]
  show PMF.map (Function.const _ (h x)) _ = _
  rw [PMF.map_const]
  rfl

theorem map_drop_uniform (a b : ℕ) {β : Type} (h : List Bool → β) :
    (BitString.uniformList (a + b)).map (fun c => h (c.drop a)) = (BitString.uniformList b).map h := by
  rw [BitString.uniformList_add, PMF.map_bind]
  have : ∀ x ∈ (BitString.uniformList a).support, ((BitString.uniformList b).map (x ++ ·)).map
      (fun c => h (c.drop a)) = (BitString.uniformList b).map h := by
    intro x hx
    have hl := BitString.length_of_mem_support_uniformList hx
    rw [PMF.map_comp]
    congr 1
    funext y; simp [Function.comp_apply, List.drop_left' hl]
  rw [show ((BitString.uniformList a).bind fun x => ((BitString.uniformList b).map (x ++ ·)).map
      (fun c => h (c.drop a))) = (BitString.uniformList a).bind fun _ => (BitString.uniformList b).map h
      from Probability.PMF.bind_congr_on_support _ _ _ this, PMF.bind_const]

/-- **The coins give the law of the new value.** -/
theorem map_selC (st : RSt) (c0 : ℕ) (lt eq : List Bool) (hlt : lt ≠ [] ↔ c0 < st.i)
    (heq : eq = [true] ↔ c0 = st.i) :
    (BitString.uniformList (nCoins p)).map (fun c => selC ell st.w lt eq st.r
      (c.take p.seedLen) (c.drop p.seedLen)) = selV p.seedLen ell st c0 := by
  unfold selC selV nCoins
  by_cases h1 : ell ≤ st.w
  · simp only [if_pos h1]
    exact map_take_uniform _ _ (fun s => (true, s))
  · simp only [if_neg h1]
    by_cases h2 : c0 < st.i
    · simp only [if_pos (hlt.mpr h2), if_pos h2]
      exact map_drop_uniform _ _ (fun s => (false, s))
    · have h2' : ¬ lt ≠ [] := fun h => h2 (hlt.mp h)
      simp only [if_neg h2', if_neg h2]
      by_cases h3 : c0 = st.i
      · simp only [if_pos (heq.mpr h3), if_pos h3]
        show PMF.map (Function.const _ (false, st.r)) _ = _
        rw [PMF.map_const]
      · have h3' : ¬ eq = [true] := fun h => h3 (heq.mp h)
        simp only [if_neg h3', if_neg h3]
        exact map_take_uniform _ _ (fun s => (true, s))

theorem lev_eq_min (st : RSt) : lev ell st = min ell st.w := by
  unfold lev; split_ifs <;> omega

theorem length_infoOf_le (C : List Bool) (st : RSt) (hC : C.length ≤ ell + 1)
    (hs : Good p ell t1 N st) :
    (infoOf (ell + 1) C (List.replicate st.w true) (List.replicate st.i true) st.r
      (List.replicate st.cap true) st.T).length ≤ Linfo p ell t1 := by
  obtain ⟨hw, hi, hr, hc, hT, he⟩ := hs
  have f1 : ∀ (P : Prop) [Decidable P], (fl P).length ≤ 1 := by
    intro P _; unfold fl; split_ifs <;> simp
  have f2 := f1 (List.drop st.T.length (List.replicate st.cap true) ≠ [])
  have f3 := f1 (List.drop st.T.length (List.replicate st.i true) ≠ [])
  have hw' : st.w ≤ 2 ^ t1 := hw.le
  unfold infoOf Linfo
  rcases h : lookV st.T (nodeOf (ell + 1) C (List.replicate st.w true)) with _ | v
  · rw [GGM.length_encodeTuple']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_replicate,
      List.length_singleton, hr, List.length_nil]
    omega
  · have hv := (he _ (lookV_mem h)).2
    simp only at hv
    have hv' : v.2.length ≤ p.seedLen + p.seedLen := by rw [hv]; split_ifs <;> omega
    rw [GGM.length_encodeTuple']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_replicate,
      List.length_singleton, hr]
    omega

theorem lf_d1P (B Be m L1 : ℕ) : (d1P B Be m L1).LoopFree := by
  simp [d1P, pA, pB, pC, pD, pD1, Prog.LoopFree, lf_rdN, lf_takeL, lf_scanL, lf_frmL, Prog.nop]

theorem cf_d1P (B Be m L1 : ℕ) : (d1P B Be m L1).CoinFree := by
  have h1 := cf_takeL L1
  have h2 := cf_scanL Be m
  have h3 := cf_frmL 24 B infoTapes
  have h4 := cf_frmL 41 B [24, 40]
  have r1 := cf_rdN (1 : Fin 42) 0 8 B
  have r2 := cf_rdN (2 : Fin 42) 0 8 B
  have r3 := cf_rdN (3 : Fin 42) 2 8 B
  have r4 := cf_rdN (4 : Fin 42) 2 8 B
  have r5 := cf_rdN (5 : Fin 42) 2 8 B
  have r6 := cf_rdN (6 : Fin 42) 2 8 B
  have r7 := cf_rdN (7 : Fin 42) 2 8 B
  simp only [Prog.CoinFree] at *
  simp [d1P, pA, pB, pC, pD, pD1, Prog.coinFreeB, Prog.nop, *]

theorem take_min_succ (C : List Bool) (w : ℕ) (hC : C.length = ell) :
    C.take (min (ell + 1) w) = C.take (min ell w) := by
  by_cases h : w ≤ ell
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
      List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- **The law of the handler machine**: the law of `hO` on the encoded states. -/
theorem run_hmM (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen)
    (hn : p.outLen = p.seedLen + p.seedLen) (C : List Bool) (st : RSt) (hC : C.length ≤ ell + 1)
    (hs : Good p ell t1 N st) :
    (hmM p ell t1 N (g.machine PRG.Alg.gen)).run (encodeTuple [C, encRSt st]) =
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
        rw [run_hmM_of p ell t1 N g f hf hfl hn _ info W I st.r CAP _ hd1 hinfoL hes (by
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
        rw [run_hmM_of p ell t1 N g f hf hfl hn _ info W I st.r CAP _ hd1 hinfoL hes (by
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
      rw [run_hmM_of p ell t1 N g f hf hfl hn _ info W I st.r CAP _ hd1 hinfoL hes (by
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
    rw [run_hmM_of p ell t1 N g f hf hfl hn _ info W I st.r CAP _ hd1 hinfoL hes (by
      intro c hc; rw [hsT c]
      exact ⟨by simp [noJobT], by simp [noJobT], Or.inr ⟨rfl, rfl⟩, by simp, by simpa using hes⟩)]
    simp only [hsT]
    unfold hO
    simp only [hCl, if_false, PMF.pure_map]
    show PMF.map (Function.const _ _) _ = _
    rw [PMF.map_const, List.append_nil]
    rfl

end Law

/-! ### The cost -/

section Cost

/-- The constant of the loop bound. -/
def KL : ℕ := 28496 + 6 * 4120 * 3 ^ 15 * 4208

/-- **A polynomial bound on the constant of the loop machine.** -/
theorem loopC_le (R Q : Machine) (N K : ℕ) :
    MLoop.loopC R Q N K ≤ KL * (N + K + R.cost + Q.cost + 1) ^ 8 := by
  set Z := N + K + R.cost + Q.cost + 1 with hZ
  have hZ1 : 1 ≤ Z := by omega
  have hRt := MLoop.time_le_cost R
  have hQt := MLoop.time_le_cost Q
  have hRd := MLoop.descLen_le_cost R
  have hQd := MLoop.descLen_le_cost Q
  have hRk := MLoop.tapes_le_cost R
  have hQk := MLoop.tapes_le_cost Q
  have hmR : machTime R ≤ 30 * Z ^ 2 :=
    (GGMRoutine.machTime_le' R).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hmQ : machTime Q ≤ 30 * Z ^ 2 :=
    (GGMRoutine.machTime_le' Q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hsR : machStates R ≤ 20 * Z ^ 2 :=
    (machStates_le R).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hsQ : machStates Q ≤ 20 * Z ^ 2 :=
    (machStates_le Q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hZ2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by norm_num) Z
  have hZ23 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have hZ38 : Z ^ 3 ≤ Z ^ 8 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have hD : (1 + (N + K + R.time + Q.time + 1)) ^ 2 ≤ 4 * Z ^ 2 := by
    calc (1 + (N + K + R.time + Q.time + 1)) ^ 2 ≤ (2 * Z) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * Z ^ 2 := by ring
  have htC : MLoop.tC R Q N K ≤ 28496 * Z ^ 3 := by
    unfold MLoop.tC
    have h1 : K * (36 + machTime R + 7000 * (1 + (N + K + R.time + Q.time + 1)) ^ 2) ≤
        Z * (28066 * Z ^ 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : Z * (28066 * Z ^ 2) = 28066 * Z ^ 3 := by ring
    omega
  have hsC : MLoop.sC R Q K ≤ 4100 * Z ^ 2 := by unfold MLoop.sC; omega
  have hdd : (R.descLen * Q.descLen) ^ 2 ≤ Z ^ 4 := by
    calc (R.descLen * Q.descLen) ^ 2 ≤ (Z * Z) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) 2
      _ = Z ^ 4 := by ring
  have hlast : 92 + 8 * R.tapes + 8 * Q.tapes + MLoop.sC R Q K ≤ 4208 * Z ^ 2 := by omega
  unfold MLoop.loopC KL
  calc MLoop.tC R Q N K + 6 * (20 + MLoop.sC R Q K) * 3 ^ 15 * (R.descLen * Q.descLen) ^ 2 *
        (92 + 8 * R.tapes + 8 * Q.tapes + MLoop.sC R Q K)
      ≤ 28496 * Z ^ 8 + 6 * (4120 * Z ^ 2) * 3 ^ 15 * Z ^ 4 * (4208 * Z ^ 2) := by
        gcongr
        · omega
        · omega
    _ = (28496 + 6 * 4120 * 3 ^ 15 * 4208) * Z ^ 8 := by ring

theorem pcount_d1P (B Be m L1 : ℕ) :
    pcount (d1P B Be m L1) ≤ 200 * (B + 1) + 5 * L1 + m * (32 * Be + 25) := by
  simp only [d1P, pA, pB, pC, pD, pD1, pcount, pcount_rdN, pcount_takeL, pcount_scanL,
    pcount_frmL, Prog.nop, infoTapes, List.length_cons, List.length_nil]
  omega

theorem pcount_r1P (B : ℕ) : pcount (r1P B) ≤ 200 * (B + 1) := by
  simp only [r1P, rA, pcount, pcount_rdN, pcount_appL, pcount_frmL, List.length_cons,
    List.length_nil]
  omega

end Cost

section Spec

variable (p : PRG.Params) (ell t1 : ℕ)

/-- Coefficients of the cost bound. -/
def cEn : ℕ := 2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * (2 * entBound p ell + 1) + 6
def kB : ℕ := 8 * (cEn p ell t1 + Linfo p ell t1 + jobBound p ell + entBound p ell + ell + 10)
def kD : ℕ := 200 * kB p ell t1 + 200 + 5 * (ell + 1) + 32 * (entBound p ell + 1) + 25
def kR : ℕ := 200 * kB p ell t1 + 200
def c1 : ℕ := KM * (kB p ell t1 + kD p ell t1 + 1) ^ 2
def c2 : ℕ := KM * (kB p ell t1 + kR p ell t1 + 1) ^ 2
def c3 : ℕ := KM * (kB p ell t1 + 2) ^ 2
def c4 : ℕ := KL * (kB p ell t1 + 2 + c2 p ell t1 + c3 p ell t1) ^ 8
noncomputable def c5 : ℕ := c4 p ell t1 * (selM p ell t1).cost ^ 6
noncomputable def c6 : ℕ := MLoop.loopC (gstepM p ell) (gfinM p ell) (jobBound p ell) (gK p ell)
def c7 : ℕ := KL * (kB p ell t1 + 2 + 2 * c3 p ell t1) ^ 8

/-- **The cost constant of the handler machine.** -/
noncomputable def hmC : ℕ :=
  500000 * c1 p ell t1 * (500000 * c5 p ell t1 * (c7 p ell t1 * c6 p ell ^ 6))

variable (N : ℕ)

theorem BB_le : BB p ell t1 N ≤ kB p ell t1 * (N + 1) := by
  have h := GGM.encBound_le p ell t1 N
  unfold BB kB
  have e : 8 * (cEn p ell t1 + Linfo p ell t1 + jobBound p ell + entBound p ell + ell + 10) * (N + 1) =
      8 * (cEn p ell t1 * (N + 1) + (Linfo p ell t1 + jobBound p ell + entBound p ell + ell + 10) * (N + 1)) := by
    ring
  rw [e]
  have : Linfo p ell t1 + jobBound p ell + entBound p ell + ell + 10 ≤
      (Linfo p ell t1 + jobBound p ell + entBound p ell + ell + 10) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold cEn
  omega

theorem cost_d1M_le : (d1M p ell t1 N).cost ≤ c1 p ell t1 * (N + 1) ^ 2 := by
  have h := cost_pM_le _ (lf_d1P (BB p ell t1 N) (entBound p ell + 1) N (ell + 1)) (BB p ell t1 N)
  have hB := BB_le p ell t1 N
  have hP := pcount_d1P (BB p ell t1 N) (entBound p ell + 1) N (ell + 1)
  set X := N + 1
  have hX : 1 ≤ X := by omega
  have hP' : pcount (d1P (BB p ell t1 N) (entBound p ell + 1) N (ell + 1)) ≤ kD p ell t1 * X := by
    have a1 : 200 * (BB p ell t1 N + 1) ≤ (200 * kB p ell t1 + 200) * X := by
      have e : (200 * kB p ell t1 + 200) * X = 200 * (kB p ell t1 * X) + 200 * X := by ring
      omega
    have a2 : 5 * (ell + 1) ≤ 5 * (ell + 1) * X := Nat.le_mul_of_pos_right _ hX
    have a3 : N * (32 * (entBound p ell + 1) + 25) ≤ (32 * (entBound p ell + 1) + 25) * X := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have e : kD p ell t1 * X = (200 * kB p ell t1 + 200) * X + 5 * (ell + 1) * X +
        (32 * (entBound p ell + 1) + 25) * X := by unfold kD; ring
    omega
  calc (d1M p ell t1 N).cost ≤ KM * (BB p ell t1 N + pcount (d1P (BB p ell t1 N)
        (entBound p ell + 1) N (ell + 1)) + 1) ^ 2 := h
    _ ≤ KM * ((kB p ell t1 + kD p ell t1 + 1) * X) ^ 2 := by
        gcongr
        have e : (kB p ell t1 + kD p ell t1 + 1) * X = kB p ell t1 * X + kD p ell t1 * X + X := by
          ring
        omega
    _ = c1 p ell t1 * X ^ 2 := by unfold c1; ring

theorem cost_r1M_le : (r1M p ell t1 N).cost ≤ c2 p ell t1 * (N + 1) ^ 2 := by
  have h := cost_pM_le _ (lf_r1P (BB p ell t1 N)) (BB p ell t1 N)
  have hB := BB_le p ell t1 N
  have hP := pcount_r1P (BB p ell t1 N)
  set X := N + 1
  have hX : 1 ≤ X := by omega
  calc (r1M p ell t1 N).cost ≤ KM * (BB p ell t1 N + pcount (r1P (BB p ell t1 N)) + 1) ^ 2 := h
    _ ≤ KM * ((kB p ell t1 + kR p ell t1 + 1) * X) ^ 2 := by
        gcongr
        have e : (kB p ell t1 + kR p ell t1 + 1) * X =
            kB p ell t1 * X + 200 * (kB p ell t1 * X) + 200 * X + X := by unfold kR; ring
        omega
    _ = c2 p ell t1 * X ^ 2 := by unfold c2; ring

theorem cost_idBB_le : (idM (BB p ell t1 N)).cost ≤ c3 p ell t1 * (N + 1) ^ 2 := by
  have h := cost_idM_le (BB p ell t1 N)
  have hB := BB_le p ell t1 N
  calc (idM (BB p ell t1 N)).cost ≤ KM * (BB p ell t1 N + 2) ^ 2 := h
    _ ≤ KM * ((kB p ell t1 + 2) * (N + 1)) ^ 2 := by
        gcongr
        have e : (kB p ell t1 + 2) * (N + 1) = kB p ell t1 * (N + 1) + 2 * (N + 1) := by ring
        omega
    _ = c3 p ell t1 * (N + 1) ^ 2 := by unfold c3; ring

/-- **The cost of the handler machine**: `≤ hmC · (cost(G) · (N + 1))^70`. -/
theorem cost_hmM_le (G : Machine) :
    (hmM p ell t1 N G).cost ≤ hmC p ell t1 * (G.cost * (N + 1)) ^ 70 := by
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
  have hL1 : (MLoop.loopMachine (selM p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N))
      (BB p ell t1 N) 1).cost ≤ c5 p ell t1 * X ^ 16 := by
    have a := MLoop.cost_loopMachine_le_pow (selM p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N))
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
      _ ≤ c4 p ell t1 * X ^ 16 * (selM p ell t1).cost ^ 6 := Nat.mul_le_mul_right _ d
      _ = c5 p ell t1 * X ^ 16 := by unfold c5; ring
  -- the second loop
  have hL2 : (MLoop.loopMachine (gsM p ell G) (idM (BB p ell t1 N)) (idM (BB p ell t1 N))
      (BB p ell t1 N) 1).cost ≤ c7 p ell t1 * X ^ 16 * (c6 p ell * G.cost ^ 6) ^ 6 := by
    have a := MLoop.cost_loopMachine_le_pow (gsM p ell G) (idM (BB p ell t1 N))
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
    have e := cost_gsM_le p ell G
    calc _ ≤ _ := a
      _ ≤ c7 p ell t1 * X ^ 16 * (c6 p ell * G.cost ^ 6) ^ 6 :=
        Nat.mul_le_mul d (Nat.pow_le_pow_left e 6)
  have hAll := Machine.cost_andThenLin_le_mul (d1M p ell t1 N)
    ((MLoop.loopMachine (selM p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N)) (BB p ell t1 N) 1).andThenLin
      (MLoop.loopMachine (gsM p ell G) (idM (BB p ell t1 N)) (idM (BB p ell t1 N)) (BB p ell t1 N) 1))
  have hIn := Machine.cost_andThenLin_le_mul
    (MLoop.loopMachine (selM p ell t1) (r1M p ell t1 N) (idM (BB p ell t1 N)) (BB p ell t1 N) 1)
    (MLoop.loopMachine (gsM p ell G) (idM (BB p ell t1 N)) (idM (BB p ell t1 N)) (BB p ell t1 N) 1)
  have hXY : X ≤ G.cost * X := Nat.le_mul_of_pos_left _ hG
  have hGY : G.cost ≤ G.cost * X := Nat.le_mul_of_pos_right _ hX
  have hInner := hIn.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hL1) hL2)
  have hTot := hAll.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 h1) hInner)
  unfold hmM
  calc _ ≤ _ := hTot
    _ = hmC p ell t1 * (X ^ 34 * G.cost ^ 36) := by unfold hmC; ring
    _ ≤ hmC p ell t1 * ((G.cost * X) ^ 34 * (G.cost * X) ^ 36) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hXY 34)
          (Nat.pow_le_pow_left hGY 36))
    _ = hmC p ell t1 * (G.cost * X) ^ 70 := by ring

/-- **The closed handler machine** (`GGM.HandlerMachineSpec`) with the constants `hmC` and `70`. -/
theorem handlerMachine_main (hn : p.outLen = 2 * p.seedLen) :
    GGM.HandlerMachineSpec p ell t1 (hmC p ell t1) 70 := by
  intro g f hf hfl N
  have hn' : p.outLen = p.seedLen + p.seedLen := by omega
  refine ⟨hmM p ell t1 N (g.machine PRG.Alg.gen), fun C st hC hs =>
    run_hmM p ell t1 N g f hf hfl hn' C st hC hs, ?_⟩
  exact cost_hmM_le p ell t1 N (g.machine PRG.Alg.gen)

end Spec

end Foundations.GGMHM
