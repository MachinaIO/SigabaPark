import Definitions.Def_Foundations_WinternitzR_Pre
import Definitions.Def_Foundations_WinternitzR_Handler
import Definitions.Def_Foundations_QFetch

/-!
# The Winternitz reduction with the query `1^1` as an explicit machine

Boneh–Shoup (v0.6), Section 14.3, proof of **Theorem 14.4** (p. 592). For `f` computed by `g`,
length-preserving on `{0,1}^n` (`n ≥ 1`), and `P` into `I_d^N`, this file builds from a forger
`A : Machine 1` the adversary `B : Machine 1` of Attack Game 14.1 with the law `ReductionLaw1`
(`Def_Foundations_Winternitz_ReductionOne`) and `cost B ≤ F · cost(g)^6 · cost A`, `F` depending
only on `p, k, t, P` — **for `d ≥ 1`**.

## `d ≥ 1` is needed

With `d = 0` no query is an index word `1^j`, `1 ≤ j ≤ d`, of Attack Game 14.1: the challenger's
state stays `none` in every run of every `B`, whereas `ReductionLaw1` puts the state `some (f x)`
in every outcome. So `Foundations.Winternitz.reduction_exists_one` (which assumes only `n ≥ 1`)
cannot hold at `d = 0` (as soon as some `g` computes a length-preserving injective `f`, e.g. the
identity). `reduction_exists_one_pos` adds `0 < d`; the security theorem only needs this case
(`one_le_positions`: `v ≥ 1` and domination freeness give `N d ≥ 1`).

## The machine `B` (as `LamportR.machB`)

1. the outer fetch (`QFetch.kit`, the transformer `fetchM 0 [true] n`): query `1^1`, get
   `y = f(x)`, run `C` on `y`;
2. `C = preW ⨟ (inlW ⨟ postW)`:
   * `preW` (`Def_Foundations_WinternitzR_Pre`): `j ← expSampler (N d) t`, `xs ←R ({0,1}^n)^N`,
     the chain table `f^{(l)}((xs.set a y)ᵢ)` by the chain loop with `N (d + 1)` chains, and the
     encoded state `stOf p f xs y j` (`A`'s input on the public key `simPk`);
   * `inlW`: the core's inlined machine `Machine.inlineOracleInit` of `fetchM 1 [] _ A` (the
     inner fetch of `A`'s input) against the joint oracle `jointOW` with the table handler
     routines `WinternitzH.HW` (`Def_Foundations_WinternitzR_Handler`);
   * `postW` (a fixed machine): entry `⌊j/d⌋` of the forgery if `A`'s output is canonical
     (`Winternitz.post`).

## Cost

`cost B ≤ redF · cost(g)^6 · cost A` with
`redF = fetchC 0 1 n · 500000 · preC · 500000 · initFactorP(HW, …) · fetchC 1 0 |advInput| ·
cost(postW)`: the degree `6` is the chain loop's (`MLoop.cost_loopMachine_le_pow`, `N (d + 1) d`
rounds); the handler tables (about `2^{v+1} · 2^{stLenW p + 1}` entries each) and the fixed
machines are constants of `p, k, t, P`.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.WinternitzR

open SigabaNeo SigabaNeo.Inline Cslib Foundations.Winternitz Foundations.Glue
open scoped ENNReal

variable (p : Params) (k t : ℕ) (P : List Bool → List ℕ)

/-! ### The post-processing -/

/-- The length of the canonical outputs. -/
def canonLenW : ℕ := 2 * p.msgLen + 1 + (2 * (p.chains * (2 * p.len + 1)) + 1)

theorem canon_lengthW {o : List Bool} (h : Canon p o) : o.length = canonLenW p := by
  obtain ⟨m, ss, rfl, hm, hss, hw⟩ := h
  have h2 := length_encodeTuple_eq ss p.len hw
  rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame,
    Tape.Prog.encodeTuple_single, Tape.Prog.length_frame, h2, hm, hss, canonLenW]

open Classical in
/-- `post p j o` of the decoded `pairOut o (encSt s)` (`j` the position of `s`). -/
noncomputable def postFW (w : List Bool) : List Bool :=
  if h : ∃ os : List Bool × LamportR.St, pairOut os.1 (LamportR.encSt os.2) = w then
    post p (Classical.choose h).2.2.1 (Classical.choose h).1
  else []

theorem postFW_pairOut (o : List Bool) (s : LamportR.St) :
    postFW p (pairOut o (LamportR.encSt s)) = post p s.2.1 o := by
  have h : ∃ os : List Bool × LamportR.St, pairOut os.1 (LamportR.encSt os.2) =
      pairOut o (LamportR.encSt s) := ⟨(o, s), rfl⟩
  rw [postFW, dif_pos h]
  obtain ⟨h1, h2⟩ := pairOut_injective (Classical.choose_spec h)
  rw [h1, LamportR.encSt_pos h2]

/-- The fixed machine of the post-processing. -/
noncomputable def postW : Machine := fixM (canonLenW p + 2 + 2 * stLenW p) (postFW p) []

theorem run_postW (o : List Bool) (s : LamportR.St) (hs : InvW p s) :
    (postW p).run (pairOut o (LamportR.encSt s)) = PMF.pure (post p s.2.1 o) := by
  rw [postW, run_fixM, cut]
  split_ifs with hl
  · rw [postFW_pairOut]
  · congr 1
    unfold post
    rw [if_neg]
    intro hc
    apply hl
    rw [LamportR.length_pairOut, canon_lengthW p hc]
    have := length_encSt_le p s hs
    omega

theorem post_chains_zero (hN : p.chains = 0) (j : ℕ) (o : List Bool) : post p j o = [] := by
  unfold post
  split_ifs
  · split
    · rename_i σ _
      split
      · rename_i ss hss
        have := Lamport.decodeArgs_length hss
        rw [hN] at this
        rw [List.length_eq_zero_iff.1 this]
        simp
      · rfl
    · rfl
  · rfl

/-! ### The machines -/

/-- The inlined simulation: `A'` (the inner fetch of `A`) against the joint oracle. -/
noncomputable def inlW (A : Machine 1) : Machine :=
  (QFetch.kit.F 1 [] (advLenW p) A).inlineOracleInit (WinternitzH.HW p P) [] (stLenW p)
    (WinternitzH.hq₀ p P + 60 * 2) (ansBoundW p)

/-- **The machine `C`** (after the query). -/
noncomputable def machC (G : Machine) (A : Machine 1) : Machine :=
  (preW p k t G).andThenLin ((inlW p P A).andThenLin (postW p))

/-- **The machine `B`**: the query `1^1`, then `C` on the answer. -/
noncomputable def machB (G : Machine) (A : Machine 1) : Machine 1 :=
  QFetch.kit.F 0 [true] p.len (machC p k t P G A)

variable (f : List Bool → List Bool)

theorem invW_stOf (hfl : LenPres p.len f) (xs : List (List Bool)) (hxs : xs.length = p.chains)
    (hw : ∀ x ∈ xs, x.length = p.len) (y : List Bool) (hy : y.length = p.len) (j : ℕ)
    (hj : j ≤ p.chains * p.iters) : InvW p (stOf p f xs y j) := by
  have hbw := words_baseW p xs y j hw hy
  have hbl : (baseW p xs y j).length = p.chains := by rw [length_baseW, hxs]
  refine ⟨?_, hj, length_tableOf p f _, words_tableOf p f hfl _ hbw hbl⟩
  have hpk : ∀ z ∈ simPk p f j xs y, z.length = p.len := by
    intro z hz
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · simp only [List.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact iterate_len hfl _ x (hw x hx)
    · exact iterate_len hfl _ y hy
  rw [stOf, length_advInput p _ (by simp [simPk, hxs]) hpk]

/-- The simulation and the post-processing on an initial state. -/
theorem run_inlPost (hR : IntoRange p.msgLen p.iters p.chains P) (hfl : LenPres p.len f)
    (A : Machine 1) (xs : List (List Bool)) (hxs : xs.length = p.chains)
    (hw : ∀ x ∈ xs, x.length = p.len) (y : List Bool) (hy : y.length = p.len) (j : ℕ)
    (hj : j ≤ p.chains * p.iters) :
    ((inlW p P A).andThenLin (postW p)).run (LamportR.encSt (stOf p f xs y j)) =
      (simRun p f P j xs y A).map fun r => post p j r.1 := by
  have hs := invW_stOf p f hfl xs hxs hw y hy j hj
  set a := advInput p (simPk p f j xs y) with ha
  set tbl := tableOf p f (baseW p xs y j) with htbl
  have hst : stOf p f xs y j = (a, j, tbl, false) := rfl
  rw [Machine.run_andThenLin, inlW, Machine.run_inlineOracleInitP _ (WinternitzH.HW p P) []
    (jointOW p P) LamportR.encSt (InvW p) (stLenW p) (WinternitzH.hq₀ p P) 60 (ansBoundW p)
    (WinternitzH.handlesPW p P _) (fun s hs => length_encSt_le p s hs) _ hs _ rfl]
  have hJ : jointOW p P (Fin.last 1, []) (stOf p f xs y j) = PMF.pure (a, stOf p f xs y j) := by
    rw [hst]
    simp [jointOW]
  rw [QFetch.kit.law 1 [] (advLenW p) A LamportR.St (jointOW p P) [] _ (by
      rw [hJ]; intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
      exact hs.adv), hJ, PMF.pure_bind, hst, runWith_jointOW p P A a j tbl, PMF.map_comp,
    PMF.bind_map]
  have hO : oracleWith p (simAnsT p P j tbl) = oracleWith p (simAns p f P j xs y) :=
    oracleWith_congr p _ _ fun m hm => simAnsT_eq p P hR f xs hxs y j m hm
  rw [hO, ← PMF.bind_pure_comp]
  unfold simRun
  rw [← ha]
  congr 1
  funext r
  simp only [Function.comp_apply]
  rw [run_postW p r.1 (rel a j tbl r.2) ⟨hs.adv, hs.pos, hs.keys, hs.words⟩]
  rfl

variable (g : Impl IterOneWay.sig)

/-- **The law of `C`** on `y ∈ {0,1}^n`. -/
theorem run_machC (hR : IntoRange p.msgLen p.iters p.chains P)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0 < p.len)
    (A : Machine 1) (y : List Bool) (hy : y.length = p.len) :
    (machC p k t P (g.machine IterOneWay.Alg.eval) A).run y =
      (NumberKit.expSampler (p.chains * p.iters) t).bind fun j0 =>
        (Lamport.uniformWords p.len p.chains).bind fun xs =>
          (simRun p f P (jfix p j0) xs y A).map fun r => post p (jfix p j0) r.1 := by
  rw [machC, Machine.run_andThenLin, run_preW p k t g f hf hfl hn y hy, PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro j0 hj0
  have hj : jfix p j0 ≤ p.chains * p.iters := jfix_le p j0 fun h =>
    DHM.DHImpl.mem_support_expSampler (Nat.pos_of_ne_zero h) hj0
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hlen, hw⟩ := Lamport.mem_support_uniformWords hxs
  exact run_inlPost p P f hR hfl A xs hlen hw y hy _ hj

/-- Without chains, `B`'s run does not depend on the position. -/
theorem redJ1_chains_zero (hN : p.chains = 0) (A : Machine 1) (j : ℕ) :
    redJ1 p f P A j = redJ1 p f P A 0 := by
  unfold redJ1
  apply Probability.PMF.bind_congr_on_support
  intro xs _
  congr 1
  funext x
  rw [show (fun r : List Bool × Log => (post p j r.1, some (f x))) = fun _ => ([], some (f x)) from
      funext fun r => by rw [post_chains_zero p hN],
    show (fun r : List Bool × Log => (post p 0 r.1, some (f x))) = fun _ => ([], some (f x)) from
      funext fun r => by rw [post_chains_zero p hN],
    show (fun _ : List Bool × Log => (([] : List Bool), some (f x))) =
      Function.const _ ([], some (f x)) from rfl, PMF.map_const, PMF.map_const]

theorem redJ1_jfix (hd : 0 < p.iters) (A : Machine 1) (j : ℕ) :
    redJ1 p f P A (jfix p j) = redJ1 p f P A j := by
  unfold jfix
  split_ifs with h
  · have hN : p.chains = 0 := by
      rcases Nat.mul_eq_zero.1 h with h | h
      · exact h
      · omega
    exact (redJ1_chains_zero p P f hN A j).symm
  · rfl

/-- **The reduction law of `B`** (`d ≥ 1`). -/
theorem reductionLaw1_machB (hR : IntoRange p.msgLen p.iters p.chains P)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0 < p.len)
    (hd : 0 < p.iters) (A : Machine 1) :
    ReductionLaw1 p (owParams k p) g f P (NumberKit.expSampler (p.chains * p.iters) t) A
      (machB p k t P (g.machine IterOneWay.Alg.eval) A) := by
  unfold ReductionLaw1
  have hO : IterOneWay.iowOracle (owParams k p) g (Fin.last 0, [true]) none =
      (uniformWord p.len).map (fun x => (f x, some (f x))) := by
    have hI : IterOneWay.IsIndex (owParams k p) [true] := by
      simp [IterOneWay.IsIndex, unary, owParams]; omega
    simp only [IterOneWay.iowOracle, if_pos hI]
    have e : (uniformWord (owParams k p).len).bind (fun x => IterOneWay.iter (owParams k p) g
        [true].length x) = (uniformWord p.len).bind (fun x => PMF.pure (f x)) := by
      apply Probability.PMF.bind_congr_on_support
      intro x hx
      have hxl := BitString.length_of_mem_support_uniformList hx
      rw [List.length_singleton, IterOneWay.iter_one]
      exact hf x hxl
    rw [e, show ((uniformWord p.len).bind fun x => PMF.pure (f x)) = (uniformWord p.len).map f from
      PMF.bind_pure_comp f _, PMF.map_comp]
    rfl
  have hB : ∀ r ∈ (IterOneWay.iowOracle (owParams k p) g (Fin.last 0, [true]) none).support,
      r.1.length ≤ p.len := by
    rw [hO]
    intro r hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact le_of_eq (hfl x (BitString.length_of_mem_support_uniformList hx))
  unfold machB
  rw [QFetch.kit.law 0 [true] p.len _ _ _ _ _ hB, hO, PMF.bind_map]
  have hC : ∀ x ∈ (uniformWord p.len).support,
      (Function.comp (fun r => (machC p k t P (g.machine IterOneWay.Alg.eval) A).runWith
        (fun q => IterOneWay.iowOracle (owParams k p) g (q.1.castSucc, q.2)) r.1 r.2)
        (fun x => (f x, some (f x)))) x =
      (NumberKit.expSampler (p.chains * p.iters) t).bind fun j0 =>
        (Lamport.uniformWords p.len p.chains).bind fun xs =>
          (simRun p f P (jfix p j0) xs (f x) A).map fun r =>
            (post p (jfix p j0) r.1, some (f x)) := by
    intro x hx
    have hxl := BitString.length_of_mem_support_uniformList hx
    simp only [Function.comp_apply]
    rw [LamportR.runWith_closed, run_machC p k t P f g hR hf hfl hn A (f x) (hfl x hxl),
      PMF.map_bind]
    congr 1
    funext j
    rw [PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl
  rw [Probability.PMF.bind_congr_on_support _ _ _ hC, PMF.bind_comm]
  congr 1
  funext j0
  rw [← redJ1_jfix p P f hd A j0]
  unfold redJ1
  rw [PMF.bind_comm]

/-! ### Cost -/

/-- **The cost factor of the reduction**: depends only on `p, k, t, P`. -/
noncomputable def redF : ℕ :=
  QFetch.fetchC 0 1 p.len * (500000 * preC p k t * (500000 *
    (initFactorP (WinternitzH.HW p P) (WinternitzH.hq₀ p P) 60 (ansBoundW p) 0 (stLenW p) *
      QFetch.fetchC 1 0 (advLenW p)) * (postW p).cost))

/-- **The cost of `B`**: `≤ redF · cost(G)^6 · cost A`. -/
theorem cost_machB_le (G : Machine) (A : Machine 1) :
    (machB p k t P G A).cost ≤ redF p k t P * G.cost ^ 6 * A.cost := by
  have h1 := QFetch.kit.cost_le 0 [true] p.len (machC p k t P G A)
  simp only [List.length_singleton] at h1
  have h2 := Machine.cost_andThenLin_le_mul (preW p k t G)
    ((inlW p P A).andThenLin (postW p))
  have h3 := Machine.cost_andThenLin_le_mul (inlW p P A) (postW p)
  have h4 := Machine.cost_inlineOracleInitP_le (QFetch.kit.F 1 [] (advLenW p) A)
    (WinternitzH.HW p P) [] (stLenW p) (WinternitzH.hq₀ p P) 60 (ansBoundW p)
  have h5 := QFetch.kit.cost_le 1 [] (advLenW p) A
  simp only [List.length_nil] at h4 h5
  have h6 := cost_preW_le p k t G
  rw [machC] at h1
  have hi : (inlW p P A).cost ≤
      initFactorP (WinternitzH.HW p P) (WinternitzH.hq₀ p P) 60 (ansBoundW p) 0 (stLenW p) *
        (QFetch.fetchC 1 0 (advLenW p) * A.cost) :=
    h4.trans (Nat.mul_le_mul_left _ h5)
  unfold machB redF
  calc _ ≤ QFetch.fetchC 0 1 p.len * ((preW p k t G).andThenLin
        ((inlW p P A).andThenLin (postW p))).cost := h1
    _ ≤ QFetch.fetchC 0 1 p.len * (500000 * (preC p k t * G.cost ^ 6) *
        (500000 * (initFactorP (WinternitzH.HW p P) (WinternitzH.hq₀ p P) 60 (ansBoundW p) 0
          (stLenW p) * (QFetch.fetchC 1 0 (advLenW p) * A.cost)) * (postW p).cost)) := by
      gcongr
      exact h2.trans (by gcongr; exact h3.trans (by gcongr))
    _ = _ := by ring

/-- **The reduction with the query `1^1`, for `d ≥ 1`**: the statement of
`Foundations.Winternitz.reduction_exists_one` with the extra hypothesis `0 < p.iters`. -/
theorem reduction_exists_one_pos (p : Params) (k t : ℕ) (P : List Bool → List ℕ)
    (hR : IntoRange p.msgLen p.iters p.chains P) (hn : 0 < p.len) (hd : 0 < p.iters) :
    ∃ F : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (owParams k p) g f → LenPres p.len f → InjOn p.len f →
      ∀ A : Machine 1, ∃ B : Machine 1,
        ReductionLaw1 p (owParams k p) g f P (NumberKit.expSampler (p.chains * p.iters) t) A B ∧
        B.cost ≤ F * IterOneWay.cost g ^ 6 * A.cost :=
  ⟨redF p k t P, fun g f hf hfl _ A =>
    ⟨machB p k t P (g.machine IterOneWay.Alg.eval) A,
      reductionLaw1_machB p k t P f g hR hf hfl hn hd A,
      cost_machB_le p k t P (g.machine IterOneWay.Alg.eval) A⟩⟩

end Foundations.WinternitzR
