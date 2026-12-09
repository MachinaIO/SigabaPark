import Definitions.Def_Foundations_HashSign_SignMachine
import Definitions.Def_Foundations_ElGamal_Fetch
import Definitions.Def_Foundations_Impl_GGM_RedOracle

/-!
# Hash-and-sign (Theorem 13.1): the simulated signer of the collision finder `B_H`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The collision finder `B_H` of
`HashSign.HReductionLaw` (`Def_Foundations_Impl_HashSign`) runs the adversary `A` against the
signer `hsEmu` it simulates and, at the end, looks for a collision among the queried messages. As
an explicit machine (`Def_Foundations_HashSign_HKits`), `B_H` runs the fetching machine
`Fetch.fetch A` (`Def_Foundations_ElGamal_Fetch`: it first queries its channel `1` with the empty
word and runs `A` on the answer, so that `A` gets the input `(params', (Λ, pk))` that `B_H` builds)
under the core's oracle inlining, with **one** stateful handler for both channels. This file
defines that handler's law and proves that it simulates `hsEmu`.

## The state and the handler

* `HSt`: a flag `fl` (has the input of `A` been handed out?), `Λ`, `pk`, `sk`, and the **log** of the
  signed messages with their digests `(mᵢ, H(Λ, mᵢ))`.
* `hF lim C st` (the handler's law, the same on both channels): if the flag is down, answer
  `advInput (Λ, pk)` and raise it; otherwise a message `C ∈ M'` is answered with
  `σ ←R S(sk, H(Λ, C))` and `(C, H(Λ, C))` is appended to the log while the log has fewer than
  `lim` entries (`lim = none`: no cap); other queries get the empty word.
* `GoodH N st`: the reachable states with the capacity `N` (log of at most `N` entries of messages
  with their digests; `Λ`, `pk`, `sk` at most the clocks of `P` and `G` long). The handler keeps
  them and answers with at most `ansCap` bits (`hF_good`).
* `postF Λ log o`: the post-processing of `B_H`: with `m` the first component of `A`'s output
  `o = (m, σ)`, the first logged pair `(mᵢ, hᵢ)` with `mᵢ ∈ M'`, `hᵢ = H(Λ, m)` and `mᵢ ≠ m` gives
  the output `(mᵢ, m)`; otherwise the empty word. `postH_postK`: it is a post-processing with the
  property `PostH`.

## Main results

* `runWith_cap`: the capacity is never reached when it exceeds `A`'s clock (`final_mono`, the
  generic query bound from `query_bounds_runOracle`, and `PRFMAC.runWith_agree`).
* `hF_stateMap`: on the states `fmap log` (flag up, the log of `hsEmu` mapped to the digests), the
  uncapped handler is `hsEmu`.
* **`runWith_fetch_hO`**: for `A.time < N`, the fetching machine of `A` against the handler from
  `st0 Λ k` is `A` on `advInput Λ pk` against `hsEmu Λ sk`, the state mapped by `fmap`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.HashSignH

open SigabaNeo Cslib Foundations.HashSign

/-- **The state of the simulated signer of `B_H`.** -/
structure HSt where
  /-- Has the input of `A` been handed out? -/
  fl : Bool
  /-- The system parameter `Λ`. -/
  lam : List Bool
  /-- The public key of `S`. -/
  pk : List Bool
  /-- The secret key of `S`. -/
  sk : List Bool
  /-- The signed messages with their digests. -/
  log : List (List Bool × List Bool)

section Defs

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig)

/-- The longest message of `M'`. -/
def maxMsg (pH : CRHash.Params) : ℕ := pH.msgLens.sup id

/-- The longest digest: the clock of `H`. -/
def hashCap (hI : Impl CRHash.sig) : ℕ := (hI.machine CRHash.Alg.hash).time

/-- The clock of `P`. -/
def lamCap (hI : Impl CRHash.sig) : ℕ := (hI.machine CRHash.Alg.setup).time

/-- The clock of `G`. -/
def keyCap (s : Impl Signature.sig) : ℕ := (s.machine Signature.Alg.keyGen).time

/-- **The law of the handler of `B_H`** (both channels), with the capacity `lim` of the log. -/
noncomputable def hF (lim : Option ℕ) (C : List Bool) (st : HSt) : PMF (List Bool × HSt) :=
  if st.fl then
    if CRHash.IsMsg pH C then
      (Signature.sign pS s st.sk (hashFn pH hI st.lam C)).map fun σ =>
        (σ, { st with log := if lim.all (fun n => decide (st.log.length < n)) = true then
          st.log ++ [(C, hashFn pH hI st.lam C)] else st.log })
    else PMF.pure ([], st)
  else PMF.pure (advInput secBits pH st.lam st.pk, { st with fl := true })

/-- The handler as an oracle with two channels (the signing channel `0` and the fetch channel `1`
of `Fetch.fetch A`). -/
noncomputable def hO (lim : Option ℕ) : Fin 2 × List Bool → StateT HSt PMF (List Bool) :=
  fun q st => hF secBits pS pH s hI lim q.2 st

/-- The initial state: flag down, empty log. -/
def st0 (Λ : List Bool) (k : List Bool × List Bool) : HSt := ⟨false, Λ, k.1, k.2, []⟩

/-- The state behind a log of `hsEmu`: flag up, the signed messages with their digests. -/
noncomputable def fmap (Λ pk sk : List Bool) (log : List (List Bool × List Bool)) : HSt :=
  ⟨true, Λ, pk, sk, log.map fun e => (e.1, hashFn pH hI Λ e.1)⟩

/-- The first component of a pair word. -/
noncomputable def fstOf (o : List Bool) : List Bool := (decodeTuple 2 o).headD []

/-- **The post-processing of `B_H`**: the first logged pair `(mᵢ, hᵢ)` with `mᵢ ∈ M'`,
`hᵢ = H(Λ, m)` and `mᵢ ≠ m` (`m` the first component of `A`'s output) gives `(mᵢ, m)`. -/
noncomputable def postF (Λ : List Bool) (log : List (List Bool × List Bool)) (o : List Bool) :
    List Bool :=
  match log.find? (fun e => decide (CRHash.IsMsg pH e.1 ∧ e.2 = hashFn pH hI Λ (fstOf o) ∧
      e.1 ≠ fstOf o)) with
  | some e => encodeTuple [e.1, fstOf o]
  | none => []

/-- The post-processing kernel of `HReductionLaw`. -/
noncomputable def postK (Λ : List Bool) (ms : List (List Bool)) (o : List Bool) :
    PMF (List Bool) :=
  PMF.pure (postF pH hI Λ (ms.map fun m => (m, hashFn pH hI Λ m)) o)

/-- The bound on the answers of the handler. -/
def ansCap : ℕ :=
  (2 * (Signature.paramsWord (params secBits pH)).length + 1) + (2 * (2 * lamCap hI + 1 + (2 * keyCap s + 1)) + 1) +
    sigCap s

/-- **The reachable states** with the capacity `N`. -/
def GoodH (N : ℕ) (st : HSt) : Prop :=
  st.log.length ≤ N ∧
    (∀ e ∈ st.log, CRHash.IsMsg pH e.1 ∧ e.2 = hashFn pH hI st.lam e.1) ∧
    st.lam.length ≤ lamCap hI ∧ st.pk.length ≤ keyCap s ∧ st.sk.length ≤ keyCap s

end Defs

variable {secBits : ℕ} {pS : Signature.Params} {pH : CRHash.Params} {s : Impl Signature.sig}
  {hI : Impl CRHash.sig}

/-! ### Lengths -/

theorem length_encodeTuple2 (a b : List Bool) :
    (encodeTuple [a, b]).length = (2 * a.length + 1) + (2 * b.length + 1) := by
  rw [ElGamalR.length_encodeTuple]
  simp

/-- A digest is at most the clock of `H` long. -/
theorem length_hashFn_le (Λ m : List Bool) : (hashFn pH hI Λ m).length ≤ hashCap hI := by
  have h : hashFn pH hI Λ m ∈ (CRHash.hash pH hI Λ m).support := by
    rw [hash_eq]; exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have hlen : (CRHash.sig CRHash.Alg.hash).outputs.length = 1 := by decide
  simp only [CRHash.hash, out1, Impl.run, PMF.map_comp, PMF.mem_support_map_iff, hlen] at h
  obtain ⟨w, hw, he⟩ := h
  rw [← he]
  exact (EtM.length_decode_le w).trans (EtM.length_run_le _ _ _ hw)

/-- A message of `M'` is at most `maxMsg` long. -/
theorem length_le_maxMsg {m : List Bool} (hm : CRHash.IsMsg pH m) : m.length ≤ maxMsg pH :=
  Finset.le_sup (f := id) hm

theorem length_advInput_le (Λ pk : List Bool) (hΛ : Λ.length ≤ lamCap hI)
    (hpk : pk.length ≤ keyCap s) :
    (advInput secBits pH Λ pk).length ≤
      (2 * (Signature.paramsWord (params secBits pH)).length + 1) + (2 * (2 * lamCap hI + 1 + (2 * keyCap s + 1)) + 1) := by
  unfold advInput
  rw [length_encodeTuple2, length_encodeTuple2]
  omega

/-! ### The handler keeps the reachable states -/

/-- **The handler keeps the reachable states**, with answers of at most `ansCap` bits. -/
theorem hF_good (N : ℕ) (C : List Bool) (st : HSt) (hs : GoodH pH s hI N st) :
    ∀ y ∈ (hF secBits pS pH s hI (some N) C st).support,
      GoodH pH s hI N y.2 ∧ y.1.length ≤ ansCap secBits pH s hI := by
  obtain ⟨hl, he, hΛ, hpk, hsk⟩ := hs
  intro y hy
  unfold hF at hy
  by_cases hf : st.fl = true
  · rw [if_pos hf] at hy
    by_cases hC : CRHash.IsMsg pH C
    · rw [if_pos hC] at hy
      obtain ⟨σ, hσ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      have hσl := sigLe pS s _ _ σ hσ
      refine ⟨⟨?_, ?_, hΛ, hpk, hsk⟩, ?_⟩
      · simp only [Option.all_some]
        split_ifs with hc
        · simp only [decide_eq_true_eq] at hc; simp; omega
        · exact hl
      · intro e hm
        simp only [Option.all_some] at hm
        split_ifs at hm with hc
        · rcases List.mem_append.mp hm with hm | hm
          · exact he e hm
          · rw [List.mem_singleton.mp hm]; exact ⟨hC, rfl⟩
        · exact he e hm
      · unfold ansCap; simp only; omega
    · rw [if_neg hC] at hy
      rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
      exact ⟨⟨hl, he, hΛ, hpk, hsk⟩, by simp⟩
  · rw [if_neg hf] at hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
    refine ⟨⟨hl, he, hΛ, hpk, hsk⟩, ?_⟩
    have := length_advInput_le (secBits := secBits) (pH := pH) st.lam st.pk hΛ hpk
    unfold ansCap; simp only; omega

/-- The handler reads only the first `maxMsg + 1` bits of a query. -/
theorem hF_take (lim : Option ℕ) (C : List Bool) (st : HSt) :
    hF secBits pS pH s hI lim C st = hF secBits pS pH s hI lim (C.take (maxMsg pH + 1)) st := by
  by_cases h : C.length ≤ maxMsg pH + 1
  · rw [List.take_of_length_le h]
  · have h1 : ¬ CRHash.IsMsg pH C := fun hm => h ((length_le_maxMsg hm).trans (by omega))
    have h2 : ¬ CRHash.IsMsg pH (C.take (maxMsg pH + 1)) := fun hm => by
      have := length_le_maxMsg hm
      rw [List.length_take] at this
      omega
    unfold hF
    simp only [if_neg h1, if_neg h2]

/-! ### The capacity is never reached -/

/-- **The capacity is never reached** when it exceeds the number of steps of `A`. -/
theorem runWith_cap (A : Machine 1) (x : List Bool) (N : ℕ) (st : HSt)
    (hN : st.log.length + A.time < N) :
    A.runWith (fun q => hF secBits pS pH s hI (some N) q.2) x st =
      A.runWith (fun q => hF secBits pS pH s hI none q.2) x st := by
  let G : HSt → Prop := fun t => t.log.length < N
  let O₁ : Fin 1 × List Bool → StateT HSt PMF (List Bool) :=
    fun q => hF secBits pS pH s hI (some N) q.2
  let O₂ : Fin 1 × List Bool → StateT HSt PMF (List Bool) :=
    fun q => hF secBits pS pH s hI none q.2
  -- the log grows by at most one entry per query
  have hgrow : ∀ lim q t, ∀ y ∈ (hF secBits pS pH s hI lim q t).support,
      t.log.length ≤ y.2.log.length ∧ y.2.log.length ≤ t.log.length + 1 := by
    intro lim q t y hy
    unfold hF at hy
    by_cases h1 : t.fl = true
    · rw [if_pos h1] at hy
      by_cases h2 : CRHash.IsMsg pH q
      · rw [if_pos h2] at hy
        obtain ⟨σ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        dsimp only
        split_ifs <;> simp
      · rw [if_neg h2, PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
    · rw [if_neg h1, PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
  have hbad : ∀ lim q t, ¬ G t → ∀ y ∈ (hF secBits pS pH s hI lim q t).support, ¬ G y.2 := by
    intro lim q t ht y hy
    have := (hgrow lim q t y hy).1
    simp only [G] at ht ⊢
    omega
  have hag : ∀ q t, G t → ∀ y, G y.2 → O₁ q t y = O₂ q t y := by
    intro q t ht y _
    simp only [G] at ht
    simp only [O₁, O₂]
    unfold hF
    have hc : (some N).all (fun n => decide (t.log.length < n)) = true := by simp [ht]
    simp only [hc]
    rfl
  have hrun := PRFMAC.runWith_agree O₁ O₂ G (fun q t ht y hy => hbad _ q.2 t ht y hy)
    (fun q t ht y hy => hbad _ q.2 t ht y hy) hag (A.machine.runOracle A.time x) st
  have hfin : ∀ lim, ∀ r ∈ (A.runWith (fun q => hF secBits pS pH s hI lim q.2) x st).support,
      G r.2 := by
    intro lim r hr
    obtain ⟨-, h2⟩ := GGM.final_mono (fun q => hF secBits pS pH s hI lim q.2)
      (fun t => t.log.length) (fun _ => True)
      (fun q t _ y hy => ⟨trivial, (hgrow lim q.2 t y hy).2⟩) A x st trivial r hr
    simp only [G]
    omega
  ext r
  by_cases hr : G r.2
  · exact hrun r hr
  · have h1 : A.runWith O₁ x st r = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hm => hr (hfin _ r hm)
    have h2 : A.runWith O₂ x st r = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hm => hr (hfin _ r hm)
    exact h1.trans h2.symm

/-! ### The simulation of `hsEmu` -/

/-- **On the states `fmap log`, the uncapped handler is `hsEmu`.** -/
theorem hF_stateMap (Λ pk sk : List Bool) (q : Fin 1 × List Bool)
    (log : List (List Bool × List Bool)) :
    hF secBits pS pH s hI none q.2 (fmap pH hI Λ pk sk log) =
      (hsEmu pS pH s hI Λ sk q log).map fun r => (r.1, fmap pH hI Λ pk sk r.2) := by
  unfold hF hsEmu fmap
  simp only [if_true]
  by_cases hq : CRHash.IsMsg pH q.2
  · simp only [if_pos hq, PMF.map_comp, Option.all_none, if_true]
    congr 1
    funext σ
    simp [Function.comp, List.map_append]
  · simp only [if_neg hq, PMF.pure_map]

/-- **The fetching machine of `A` against the handler** is `A` on `advInput Λ pk` against
`hsEmu Λ sk`, the state mapped by `fmap`. -/
theorem runWith_fetch_hO (A : Machine 1) (x Λ : List Bool) (k : List Bool × List Bool) (N : ℕ)
    (hN : A.time < N) :
    (Fetch.fetch A).runWith (hO secBits pS pH s hI (some N)) x (st0 Λ k) =
      (A.runWith (hsEmu pS pH s hI Λ k.2) (advInput secBits pH Λ k.1) []).map
        fun r => (r.1, fmap pH hI Λ k.1 k.2 r.2) := by
  rw [Fetch.runWith_fetch]
  have h0 : hO secBits pS pH s hI (some N) (1, []) (st0 Λ k) =
      PMF.pure (advInput secBits pH Λ k.1, fmap pH hI Λ k.1 k.2 []) := by
    simp only [hO, hF, st0, fmap]
    rfl
  rw [h0, PMF.pure_bind]
  have hc := runWith_cap (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI) A
    (advInput secBits pH Λ k.1) N (fmap pH hI Λ k.1 k.2 []) (by simp [fmap]; exact hN)
  refine hc.trans ?_
  unfold Machine.runWith
  exact Relay.runWith_stateMap (hsEmu pS pH s hI Λ k.2) (fun q => hF secBits pS pH s hI none q.2)
    (fmap pH hI Λ k.1 k.2) (fun q log => hF_stateMap Λ k.1 k.2 q log) _ []

/-! ### The post-processing -/

theorem fstOf_pair (m σ : List Bool) : fstOf (encodeTuple [m, σ]) = m := by
  unfold fstOf
  rw [show (2 : ℕ) = [m, σ].length from rfl, decodeTuple_encodeTuple]
  rfl

/-- **The post-processing of `B_H` has the property `PostH`.** -/
theorem postH_postK : PostH pH hI (postK pH hI) := by
  intro Λ m σ ms hm hex w hw
  unfold postK at hw
  rw [PMF.support_pure, Set.mem_singleton_iff] at hw
  subst hw
  unfold postF
  rw [fstOf_pair]
  obtain ⟨mi, hmi, hc⟩ := hex
  set p : List Bool × List Bool → Bool := fun e => decide (CRHash.IsMsg pH e.1 ∧
    e.2 = hashFn pH hI Λ m ∧ e.1 ≠ m)
  have hsome : (ms.map fun m' => (m', hashFn pH hI Λ m')).find? p ≠ none := by
    rw [Ne, List.find?_eq_none]
    intro hall
    have := hall (mi, hashFn pH hI Λ mi) (List.mem_map.mpr ⟨mi, hmi, rfl⟩)
    apply this
    simp only [p, decide_eq_true_eq]
    exact ⟨hc.1, hc.2.2.2, hc.2.2.1⟩
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hsome
  rw [he]
  have hp := List.find?_some he
  have hmem := List.mem_of_find?_eq_some he
  obtain ⟨m', -, rfl⟩ := List.mem_map.mp hmem
  simp only [p, decide_eq_true_eq] at hp
  exact ⟨m', m, rfl, hp.1, hm, hp.2.2, hp.2.1⟩

end Foundations.HashSignH
