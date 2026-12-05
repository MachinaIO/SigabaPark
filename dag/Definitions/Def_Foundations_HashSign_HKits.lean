import Definitions.Def_Foundations_HashSign_HOracle
import Definitions.Def_Foundations_Impl_GGM_RoutineMach
import Definitions.Def_Foundations_StreamCipher_Reduction

/-!
# Hash-and-sign (Theorem 13.1): the collision finder `B_H` as an explicit machine

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). This file builds the collision finder `B_H` of
`HashSign.HReductionLaw` from an adversary `A : Machine 1` and three closed machines, and proves
its reduction law (`hReductionLaw_machBH`). The cost and the theorem node
`Foundations.HashSign.hReduction_exists_polyE` are in `Def_Foundations_HashSign_HCost`.

## The machine

With the capacity `N > A.time` of the log,

  `B_H = Pre ⨟ (Inl ⨟ Post)`   (`Machine.andThenLin`)

* `Pre` (on `(paramsH, Λ)`): draws `(pk, sk) ←R G` and outputs the encoded initial state
  `encH (st0 Λ (pk, sk))` (`PreLaw`);
* `Inl = (Fetch.fetch A).inlineOracleInit (fun _ => R) [] (EH N) q₀ (ansCap)`: the core's oracle
  inlining of the fetching machine of `A` (`Def_Foundations_ElGamal_Fetch`), **both** of its channels
  answered by the same handler routine `R` realizing the handler law `hF (some N)`
  (`Def_Foundations_HashSign_HOracle`) on the encoded reachable states (`RoutineLaw`); it outputs
  `pairOut o (encH st)` (`o` the output of `A`, `st` the final state);
* `Post`: on `pairOut o (encH st)` outputs `postF Λ log o` (`PostLaw`).

`encH st = ⟨[fl], Λ, pk, sk, ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩, …⟩⟩` (`encodeTuple`), of at most `EH N` bits on the
reachable states (`length_encH_le`).

## The closed machines (specifications)

* `HandlerSpec c d`: for every `s`, `hI` and capacity `N` a closed machine mapping
  `encodeTuple [C, encH st]` (`|C| ≤ maxMsg + 1`, `st` reachable) to the law of `hF (some N) C st`,
  of cost `≤ c ((cost s + cost hI)(N + 1))^d`; the generic plumbing
  `GGMRoutine.routine_of_machine_main` turns it into the handler routine;
* `PreSpec c d`: the preparation `Pre`, of cost `≤ c (cost s + cost hI)^d`;
* `PostSpec c d`: for inputs of at most `k` bits, the post-processing, of cost
  `≤ c ((cost s + cost hI)(k + 1))^d`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.HashSignH

open SigabaNeo SigabaNeo.Inline Cslib Foundations.HashSign

/-! ### The encoding of the states -/

/-- The encoded log. -/
def encLog (log : List (List Bool × List Bool)) : List Bool :=
  encodeTuple (log.map fun e => encodeTuple [e.1, e.2])

/-- **The encoding of the states of the simulated signer.** -/
def encH (st : HSt) : List Bool := encodeTuple [[st.fl], st.lam, st.pk, st.sk, encLog st.log]

theorem length_encodeTuple_le (w : ℕ) (xs : List (List Bool)) (h : ∀ v ∈ xs, v.length ≤ w) :
    (encodeTuple xs).length ≤ xs.length * (2 * w + 1) := by
  rw [ElGamalR.length_encodeTuple]
  have := List.sum_le_card_nsmul (xs.map fun x => 2 * x.length + 1) (2 * w + 1) (by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    have := h v hv
    omega)
  simpa using this

section Bounds

variable (pH : CRHash.Params) (s : Impl Signature.sig) (hI : Impl CRHash.sig)

/-- The bound on a log entry. -/
def entCap : ℕ := 2 * maxMsg pH + 2 * hashCap hI + 2

/-- **The bound on the encoded reachable states** with the capacity `N`. -/
def EH (N : ℕ) : ℕ :=
  3 + (2 * lamCap hI + 1) + 2 * (2 * keyCap s + 1) + (2 * (N * (2 * entCap pH hI + 1)) + 1)

end Bounds

variable {secBits : ℕ} {pS : Signature.Params} {pH : CRHash.Params} {s : Impl Signature.sig}
  {hI : Impl CRHash.sig}

theorem length_encH_le (N : ℕ) (st : HSt) (hs : GoodH pH s hI N st) :
    (encH st).length ≤ EH pH s hI N := by
  obtain ⟨hl, he, hΛ, hpk, hsk⟩ := hs
  have hlog : (encLog st.log).length ≤ N * (2 * entCap pH hI + 1) := by
    unfold encLog
    refine (length_encodeTuple_le (entCap pH hI) _ ?_).trans ?_
    · intro v hv
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hv
      obtain ⟨hm, hh⟩ := he e he'
      rw [length_encodeTuple2]
      have h1 := length_le_maxMsg hm
      have h2 : e.2.length ≤ hashCap hI := by rw [hh]; exact length_hashFn_le _ _
      unfold entCap
      omega
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ hl
  unfold encH EH
  rw [ElGamalR.length_encodeTuple]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton]
  omega

/-! ### The specifications -/

section Specs

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)

/-- **The closed handler machines**: per capacity `N`, the law of `hF (some N)` on
`encodeTuple [C, encH st]`. -/
def HandlerSpec (c d : ℕ) : Prop :=
  ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (N : ℕ), ∃ M : Machine,
    (∀ C st, C.length ≤ maxMsg pH + 1 → GoodH pH s hI N st →
      M.run (encodeTuple [C, encH st]) =
        (hF secBits pS pH s hI (some N) C st).map fun y => encodeTuple [y.1, encH y.2]) ∧
    M.cost ≤ c * ((Signature.cost s + CRHash.cost hI) * (N + 1)) ^ d

/-- The law of the preparation. -/
def PreLaw (s : Impl Signature.sig) (hI : Impl CRHash.sig) (M : Machine) : Prop :=
  ∀ Λ ∈ (CRHash.setup pH hI).support,
    M.run (encodeTuple [CRHash.paramsWord pH, Λ]) =
      (Signature.keyGen pS s).map fun k => encH (st0 Λ k)

/-- **The preparation machines.** -/
def PreSpec (c d : ℕ) : Prop :=
  ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ M : Machine, PreLaw pS pH s hI M ∧
    M.cost ≤ c * (Signature.cost s + CRHash.cost hI) ^ d

/-- **The post-processing machines**, for inputs of at most `k` bits. -/
def PostSpec (c d : ℕ) : Prop :=
  ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig) (k : ℕ), ∃ M : Machine,
    (∀ N o st, GoodH pH s hI N st → (pairOut o (encH st)).length ≤ k →
      M.run (pairOut o (encH st)) = PMF.pure (postF pH hI st.lam st.log o)) ∧
    M.cost ≤ c * ((Signature.cost s + CRHash.cost hI) * (k + 1)) ^ d

end Specs

/-! ### The machine -/

/-- The law of a handler routine for the capacity `N` within `q₀` steps. -/
def RoutineLaw (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
    (hI : Impl CRHash.sig) {m : ℕ} (R : Routine (m + 3)) (N q₀ : ℕ) : Prop :=
  ∀ q st, GoodH pH s hI N st →
    R.RunsIn q₀ (layout q [] (encH st))
      ((hF secBits pS pH s hI (some N) (q.take (maxMsg pH + 1)) st).map
        fun y => layout q y.1 (encH y.2))

/-- The inlined fetching machine of `A`. -/
noncomputable def inlH (secBits : ℕ) (pH : CRHash.Params) (s : Impl Signature.sig)
    (hI : Impl CRHash.sig) (A : Machine 1) {m : ℕ} (R : Routine (m + 3)) (N q₀ : ℕ) : Machine :=
  (Fetch.fetch A).inlineOracleInit (fun _ : Fin 2 => R) [] (EH pH s hI N) (q₀ + 0 * 2)
    (ansCap secBits pH s hI)

/-- **The collision finder `B_H`.** -/
noncomputable def machBH (secBits : ℕ) (pH : CRHash.Params) (s : Impl Signature.sig)
    (hI : Impl CRHash.sig) (Pre Post : Machine) (A : Machine 1) {m : ℕ} (R : Routine (m + 3))
    (N q₀ : ℕ) : Machine :=
  Pre.andThenLin ((inlH secBits pH s hI A R N q₀).andThenLin Post)

/-- The routine handles both channels of the fetching machine. -/
theorem handlesP_of_routine (A : Machine 1) {m : ℕ} (R : Routine (m + 3)) (N q₀ : ℕ)
    (hR : RoutineLaw secBits pS pH s hI R N q₀) :
    HandlesP (Fetch.fetch A) (fun _ : Fin 2 => R) (hO secBits pS pH s hI (some N)) encH
      (GoodH pH s hI N) q₀ 0 (ansCap secBits pH s hI) where
  runs o b st _ hs := by
    have h := hR b st hs
    rw [← hF_take] at h
    exact h.mono (by simp)
  inv o b st _ hs y hy := hF_good N b st hs y hy

/-- The runs of `A` against `hsEmu` log at most `A.time` messages. -/
theorem hsEmu_final (A : Machine 1) (Λ sk x : List Bool) :
    ∀ r ∈ (A.runWith (hsEmu pS pH s hI Λ sk) x []).support,
      (∀ e ∈ r.2, CRHash.IsMsg pH e.1) ∧ r.2.length ≤ A.time := by
  intro r hr
  have h := GGM.final_mono (hsEmu pS pH s hI Λ sk) List.length
    (fun log => ∀ e ∈ log, CRHash.IsMsg pH e.1) (by
      intro q log hlog y hy
      unfold hsEmu at hy
      split_ifs at hy with hq
      · obtain ⟨σ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        refine ⟨fun e he => ?_, by simp⟩
        rcases List.mem_append.mp he with he | he
        · exact hlog e he
        · rw [List.mem_singleton.mp he]; exact hq
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨hlog, by simp⟩) A x [] (by simp) r hr
  simpa using h

/-- The final states are reachable. -/
theorem goodH_fmap (N : ℕ) (Λ pk sk : List Bool) (log : List (List Bool × List Bool))
    (hlog : ∀ e ∈ log, CRHash.IsMsg pH e.1) (hl : log.length ≤ N) (hΛ : Λ.length ≤ lamCap hI)
    (hpk : pk.length ≤ keyCap s) (hsk : sk.length ≤ keyCap s) :
    GoodH pH s hI N (fmap pH hI Λ pk sk log) := by
  refine ⟨by simpa [fmap] using hl, ?_, hΛ, hpk, hsk⟩
  intro e he
  simp only [fmap, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact ⟨hlog e' he', rfl⟩

/-- **The reduction law of `B_H`.** -/
theorem hReductionLaw_machBH (A : Machine 1) (Pre Post : Machine) {m : ℕ} (R : Routine (m + 3))
    (N q₀ : ℕ) (hN : A.time < N) (hPre : PreLaw pS pH s hI Pre)
    (hR : RoutineLaw secBits pS pH s hI R N q₀)
    (hPost : ∀ o st, GoodH pH s hI N st → o.length ≤ A.time →
      Post.run (pairOut o (encH st)) = PMF.pure (postF pH hI st.lam st.log o)) :
    HReductionLaw secBits pS pH s hI A (machBH secBits pH s hI Pre Post A R N q₀) := by
  refine ⟨postK pH hI, postH_postK, fun Λ hΛ => ?_⟩
  have hΛl : Λ.length ≤ lamCap hI := HashSignM.len_setup_le pH hI hΛ
  unfold machBH
  rw [Machine.run_andThenLin, hPre Λ hΛ, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hkl := HashSignM.len_keys_le pS s hk
  have hg0 : GoodH pH s hI N (st0 Λ k) :=
    ⟨by simp [st0], by simp [st0], hΛl, hkl.1, hkl.2⟩
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin, inlH,
    Machine.run_inlineOracleInitP (Fetch.fetch A) (fun _ : Fin 2 => R) []
      (hO secBits pS pH s hI (some N)) encH (GoodH pH s hI N) (EH pH s hI N) q₀ 0
      (ansCap secBits pH s hI) (handlesP_of_routine A R N q₀ hR) (length_encH_le N)
      (st0 Λ k) hg0 _ rfl,
    runWith_fetch_hO A [] Λ k N hN, PMF.map_comp, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  obtain ⟨hlog, hlen⟩ := hsEmu_final A Λ k.2 _ r hr
  have hg := goodH_fmap N Λ k.1 k.2 r.2 hlog (hlen.trans hN.le) hΛl hkl.1 hkl.2
  have ho := StreamCipher.length_output_le A (hsEmu pS pH s hI Λ k.2) _ [] r hr
  simp only [Function.comp_apply]
  rw [hPost r.1 _ hg ho]
  unfold postK
  congr 1
  simp [fmap, List.map_map, Function.comp_def]

end Foundations.HashSignH
