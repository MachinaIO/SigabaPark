import Definitions.Def_Foundations_PRGPar_LoopP
import Definitions.Def_Foundations_PRGPar_SampleP

/-! # Parallel hybrid reduction on the explicit queue machine -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Foundations.PRGParP
open SigabaNeo Cslib Turing PRGPar GlueP Glue

/-- The active hybrid consists of a uniform prefix, the challenge and a generated suffix. -/
theorem emb_split {n j : ℕ} (hj : j < n) (r : List Bool) (us ys : List (List Bool))
    (hu : us.length = n) (hy : ys.length = n) :
    embW n j r us ys = us.take j ++ r :: ys.drop (j+1) := by
  apply List.ext_getElem
  · simp [embW,hu,hy,Nat.min_eq_left hj.le]; omega
  · intro i h₁ h₂
    simp only [embW,List.getElem_map,List.getElem_range]
    have htn : (us.take j).length = j := by simp [hu,hj.le]
    by_cases h : i < j
    · rw [if_pos h,List.getElem_append_left (by omega),List.getElem_take,List.getD_eq_getElem _ _ (by omega)]
    · rw [if_neg h,List.getElem_append_right (by omega)]
      by_cases e : i = j
      · subst i; simp [htn]
      · simp only [if_neg e]
        simp only [htn]
        have hi : i-j = (i-(j+1))+1 := by omega
        simp only [hi,List.getElem_cons_succ,List.getElem_drop]
        rw [List.getD_eq_getElem _ _ (by simp [embW] at h₁; omega)]
        congr 1; omega

theorem take_blocks {j L : ℕ} (us : List (List Bool)) (hj : j ≤ us.length)
    (hu : ∀ u ∈ us, u.length = L) : us.flatten.take (j*L) = (us.take j).flatten := by
  have hl := length_flatten_eq L (us.take j) (fun u h => hu u (List.mem_of_mem_take h))
  simp only [List.length_take,Nat.min_eq_left hj] at hl
  conv_lhs => rw [← List.take_append_drop j us, List.flatten_append, ← hl,List.take_left]

variable (p : PRG.Params) (n sb t : ℕ)

noncomputable def pre (G : Machine) := (sampMP p n sb t).andThenLin
  (MLoop.loopMachine G (stepMP p n sb) (finMP p n sb true) (cap p n sb) n)

noncomputable def advM (G A : Machine) :=
  if p.outLen = 0 then (wordMP (PRG.challengeWord (parParams p n sb) [])).andThenLin A
  else (pre p n sb t G).andThenLin A

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

theorem run_init (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (j : ℕ) (z : List Bool) (hz : z.length = p.outLen) (xs us : List (List Bool))
    (hxl : xs.length = n) (hul : us.length = n)
    (hx : ∀ x ∈ xs, x.length = p.seedLen) (hu : ∀ u ∈ us, u.length = p.outLen) :
    (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepMP p n sb) (finMP p n sb true) (cap p n sb) n).run
      (initState p n j z xs.flatten us.flatten) =
      PMF.pure (PRG.challengeWord (parParams p n sb) (embW n j z us (xs.map f)).flatten) := by
  have hlu := length_flatten_eq p.outLen us hu
  rw [hul] at hlu
  have finish (a : List Bool) (k : ℕ) (hg : Good p n a k xs) :
      (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepMP p n sb) (finMP p n sb true) (cap p n sb) n).run
        (state p a k xs.flatten) = PMF.pure (PRG.challengeWord (parParams p n sb) (result f a k xs)) := by
    have h := run_loopP p n sb g f hf hfl hL (finMP p n sb true) a k xs hg
    rw [hxl] at h
    have hlen := length_flatten_eq p.outLen ((xs.drop k).map f) (by
      intro y hy; obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy; exact hfl _ (hx _ (List.mem_of_mem_drop hx')))
    rw [h,run_finMP p n sb true _ (by simp only [result,List.length_append,hlen,List.length_map,List.length_drop]; exact hg.room)]
    rfl
  unfold initState
  by_cases hj : j < n
  · rw [if_pos hj]
    have ht := Nat.mul_le_mul_right p.outLen hj.le
    have he : j*p.outLen + p.outLen + (n-(j+1))*p.outLen = n*p.outLen := by
      rw [← Nat.succ_mul, ← Nat.add_mul]; congr 1; omega
    rw [finish _ _ ⟨hxl.le,by omega,hx,by simp [List.length_take,hlu,hz,hxl,ht,he]⟩,
      emb_split hj z us _ hul (by simp [hxl]), result, take_blocks _ (by omega) hu]
    simp [List.map_drop,List.append_assoc]
  · rw [if_neg hj,finish _ _ ⟨hxl.le,hxl.ge,hx,by simp [hxl,hlu]⟩,
      embW_of_le _ _ (by omega),mixW_self _ _ _ hul]
    simp [result,← hxl]

theorem run_pre (hn : n ≤ 2^t) (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (r : List Bool) (hr : r.length = p.outLen) :
    (pre p n sb t (g.machine PRG.Alg.gen)).run (PRG.challengeWord p r) =
      (NumberKit.expSampler (2 ^ t) t).bind fun j =>
        (Lamport.uniformWords p.seedLen n).bind fun xs =>
          (Lamport.uniformWords p.outLen n).bind fun us =>
            PMF.pure (PRG.challengeWord (parParams p n sb) (embW n j r us (xs.map f)).flatten) := by
  set R := (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepMP p n sb) (finMP p n sb true)
    (cap p n sb) n).run with hR
  rw [pre,Machine.run_andThenLin,run_sampMP p n sb t hn r hr,PMF.bind_map]
  -- split the coins
  have hs1 := BitString.uniformList_bind_split t (n * p.seedLen + n * p.outLen)
    (fun a w' => R (initState p n (SigabaNeo.Lattices.Algo.val a % 2^t) r (w'.take (n * p.seedLen)) (w'.drop (n * p.seedLen))))
  have hs2 : ∀ a, ((BitString.uniformList (n * p.seedLen + n * p.outLen)).bind fun w' =>
      R (initState p n (SigabaNeo.Lattices.Algo.val a % 2^t) r (w'.take (n * p.seedLen)) (w'.drop (n * p.seedLen)))) =
      (BitString.uniformList (n * p.seedLen)).bind fun b =>
        (BitString.uniformList (n * p.outLen)).bind fun c => R (initState p n (SigabaNeo.Lattices.Algo.val a % 2^t) r b c) :=
    fun a => BitString.uniformList_bind_split _ _ (fun b c => R (initState p n (SigabaNeo.Lattices.Algo.val a % 2^t) r b c))
  change ((BitString.uniformList _).bind fun w => R (sampleF p n t r w)) = _
  refine hs1.trans ?_
  simp only [hs2]
  -- the chain on every sampled state
  have e2 : ∀ a ∈ (BitString.uniformList t).support,
      ((BitString.uniformList (n * p.seedLen)).bind fun b =>
        (BitString.uniformList (n * p.outLen)).bind fun c => R (initState p n (SigabaNeo.Lattices.Algo.val a % 2^t) r b c)) =
      (fun j => (Lamport.uniformWords p.seedLen n).bind fun xs =>
          (Lamport.uniformWords p.outLen n).bind fun us =>
            PMF.pure (PRG.challengeWord (parParams p n sb) (embW n j r us (xs.map f)).flatten))
        (SigabaNeo.Lattices.Algo.val a % 2 ^ t) := by
    intro a _
    have hj : SigabaNeo.Lattices.Algo.val a % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
    simp only
    rw [← Lamport.uniformList_chunks p.seedLen n, PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro b hb
    have hbl := BitString.length_of_mem_support_uniformList hb
    simp only [Function.comp_apply]
    rw [← Lamport.uniformList_chunks p.outLen n, PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro c hc
    have hcl := BitString.length_of_mem_support_uniformList hc
    simp only [Function.comp_apply]
    set xs := Lamport.chunks p.seedLen n b
    set us := Lamport.chunks p.outLen n c
    have hxl : xs.length = n := length_chunks _ n b
    have hxw : ∀ x ∈ xs, x.length = p.seedLen := chunks_words _ n b hbl
    have hul : us.length = n := length_chunks _ n c
    have huw : ∀ u ∈ us, u.length = p.outLen := chunks_words _ n c hcl
    rw [hR, ← show xs.flatten = b from flatten_chunks _ _ _ hbl,
      ← show us.flatten = c from flatten_chunks _ _ _ hcl]
    exact run_init p n sb g f hf hfl hL _ r hr xs us hxl hul hxw huw
  rw [Probability.PMF.bind_congr_on_support _ _ _ e2]
  exact LamportR.bind_coins t (2 ^ t) (fun j => (Lamport.uniformWords p.seedLen n).bind fun xs =>
    (Lamport.uniformWords p.outLen n).bind fun us =>
      PMF.pure (PRG.challengeWord (parParams p n sb) (embW n j r us (xs.map f)).flatten))

/-- **The reduction law of `B` with the loop.** -/
theorem reductionLaw_advM (hn : n ≤ 2^t) (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (A : Machine) :
    ReductionLaw p n sb t f A (advM p n sb t (g.machine PRG.Alg.gen) A) := by
  intro r hr
  unfold advM
  split_ifs with h0
  · rw [Machine.run_andThenLin, run_wordMP, PMF.pure_bind]
    unfold redLaw
    have hin : ∀ j, ∀ xs ∈ (Lamport.uniformWords p.seedLen n).support,
        ∀ us ∈ (Lamport.uniformWords p.outLen n).support,
        A.run (PRG.challengeWord (parParams p n sb) (embW n j r us (xs.map f)).flatten) =
          A.run (PRG.challengeWord (parParams p n sb) []) := by
      intro j xs hxs us hus
      have hx := (Lamport.mem_support_uniformWords hxs).2
      have hu := (Lamport.mem_support_uniformWords hus).2
      have hr0 : r = [] := List.length_eq_zero_iff.mp (by rw [hr, h0])
      have hu0 : ∀ u ∈ us, u = [] := fun u hu' => List.length_eq_zero_iff.mp (by rw [hu u hu', h0])
      have hy0 : ∀ y ∈ xs.map f, y = [] := by
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨x, hx', rfl⟩ := hy
        exact List.length_eq_zero_iff.mp (by rw [hfl x (hx x hx'), h0])
      congr 2
      refine flatten_eq_nil_of fun w hw => ?_
      simp only [embW, List.mem_map] at hw
      obtain ⟨i, -, rfl⟩ := hw
      split_ifs
      · exact getD_nil_of hu0 i
      · exact hr0
      · exact getD_nil_of hy0 i
    symm
    calc _ = (NumberKit.expSampler (2 ^ t) t).bind fun _ =>
          (Lamport.uniformWords p.seedLen n).bind fun _ =>
            (Lamport.uniformWords p.outLen n).bind fun _ =>
              A.run (PRG.challengeWord (parParams p n sb) []) := by
          refine congrArg _ (funext fun j => ?_)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun xs hxs => ?_
          exact Probability.PMF.bind_congr_on_support _ _ _ fun us hus => hin j xs hxs us hus
      _ = _ := by simp only [PMF.bind_const]
  · have hL : 0 < p.outLen := Nat.pos_of_ne_zero h0
    rw [Machine.run_andThenLin, run_pre p n sb t g f hn hf hfl hL r hr, redLaw]
    simp only [PMF.bind_bind, PMF.pure_bind]

end Foundations.PRGParP
