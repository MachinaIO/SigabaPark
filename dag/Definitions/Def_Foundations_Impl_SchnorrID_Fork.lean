import Definitions.Def_Foundations_Impl_SchnorrID
import Definitions.Def_Foundations_Impl_SchnorrID_Split

/-!
# Rewinding an impersonator of Schnorr's identification protocol: the challenger

Boneh–Shoup (v0.6), proof of Theorem 19.1 (p. 759): the DL adversary `B` plays the challenger of
Attack Game 18.1 (direct attack, `ID.Attack.direct`) to the impersonator `A`, with `u = g^α` as
`vk`; it stops `A` when `A` sends its commitment `u_t` (it opens the impersonation attempt,
channel `1` of a `Machine 3` = the challenger's channel `4`), answers a challenge `c`, lets `A`
finish, **rewinds** `A` to the stopping point and answers a fresh `c'`.

This file analyses the challenger at the law level (`Def_Foundations_Impl_SchnorrID_Split`):

* `odir`: the direct-attack challenger seen by a `Machine 3`; `orec`: the same, also **recording**
  the response `z` of the accepted attempt (`runWith_orec_proj`: it runs as `odir`).
* `stopQ`: the stopping test (verifier open after "begin impersonation").
* `Inv0`: before the stopping point no verifier instance exists and nothing is won
  (`orec_inv0`); so a run that never stops is lost (`won_of_inl`).
* `orec_stop`: at the stopping point (under `Laws`), the challenger answers through a uniform
  `c ∈ {0,1}^ℓ` (`ansF`, `updF`); this is the challenge of the rewinding lemma.
* `InvPost`: after the stopping point the only verifier instance is the attempt with state
  `(u_t, c)`, and a win records a `z` with `Acc u u_t c z` (`orec_post`, `post_of_upd`).
* `acc_of_answer`: every winning continuation records an accepting response for the stopping
  commitment and its challenge — what extraction (`extWord_eq`) needs.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib

/-- The queries of a direct-attack adversary: its channel (`0` begin impersonation, `1` verifier
open, `2` verifier finish) and the word. -/
abbrev Q3 := Fin 3 × List Bool

/-- The recording challenger's state: the game state and the recorded response, if any. -/
abbrev RState := ID.GameState × Option (List Bool)

/-- The challenges `{0,1}^ℓ`, as a finite type (the word is `List.ofFn c`). -/
abbrev Chal (ℓ : ℕ) := Fin ℓ → Bool

/-- The direct-attack challenger with keys `(vk, sk)`, seen by a `Machine 3`: its channel `i` is
the challenger's channel `Attack.direct.channels[i]` (`3, 4, 5`). -/
noncomputable def odir (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool) :
    Q3 → StateT ID.GameState PMF (List Bool) := fun q =>
  ID.oracle p impl ID.Attack.direct vk sk (ID.Attack.direct.channels.get q.1, q.2)

/-- The response `z` of a verifier-finish word `(j, z)`. -/
noncomputable def zOf (w : List Bool) : List Bool :=
  match decodeArgs 2 w with
  | some [_, z] => z
  | _ => []

/-- The **recording** challenger: `odir`, also recording the response of the query that makes
the game won. -/
noncomputable def orec (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool) :
    Q3 → StateT RState PMF (List Bool) := fun q sr =>
  (odir p impl vk sk q sr.1).map fun as =>
    (as.1, (as.2, if q.1 = 2 ∧ as.2.won = true ∧ sr.1.won = false then some (zOf q.2) else sr.2))

/-- Stop at a verifier open after "begin impersonation": the impersonation attempt. -/
def stopQ (q : Q3) (sr : RState) : Bool := decide (q.1 = 1) && sr.1.impersonating

/-- The challenger's answer to the attempt with challenge `c`: `(j, c)`. -/
def ansF {ℓ : ℕ} (_ : Q3) (sr : RState) (c : Chal ℓ) : List Bool :=
  encodeTuple [unary sr.1.verifiers.length, List.ofFn c]

/-- The challenger's state after the attempt with challenge `c`. -/
def updF {ℓ : ℕ} (q : Q3) (sr : RState) (c : Chal ℓ) : RState :=
  (⟨sr.1.impersonating, sr.1.provers, sr.1.verifiers ++ [some (vstOf q.2 (List.ofFn c), true)],
      sr.1.attempts + 1, sr.1.won⟩, sr.2)

/-- The event "the impersonation succeeded". -/
def winW (x : List Bool × RState) : Bool := x.2.1.won

theorem runWith_orec_proj {α : Type} (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool)
    (prog : Split.Prog Q3 (List Bool) α) (sr : RState) :
    (ProbOracleComp.runWith (orec p impl vk sk) prog sr).map (Prod.map id Prod.fst) =
      ProbOracleComp.runWith (odir p impl vk sk) prog sr.1 :=
  Split.runWith_map_proj _ _ Prod.fst (fun q sr => by
    rw [orec, PMF.map_comp]; exact PMF.map_id _) prog sr

/-! ### The three channels -/

section Channels

variable (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool)

theorem odir_zero (w : List Bool) (s : ID.GameState) :
    odir p impl vk sk (0, w) s = PMF.pure ([], { s with impersonating := true }) := rfl

theorem odir_one (w : List Bool) (s : ID.GameState) :
    odir p impl vk sk (1, w) s =
      if ID.mayOpenVerifier ID.Attack.direct s then
        (ID.verify1 p impl vk w).map fun cv =>
          (encodeTuple [unary s.verifiers.length, cv.1],
            { s with verifiers := s.verifiers ++ [some (cv.2, s.impersonating)],
                     attempts := if s.impersonating then s.attempts + 1 else s.attempts })
      else PMF.pure ([], s) := rfl

theorem odir_two (w : List Bool) (s : ID.GameState) :
    odir p impl vk sk (2, w) s =
      match decodeArgs 2 w with
      | some [jw, z] =>
        match ID.decodeIndex jw with
        | some j =>
          match s.verifiers.getD j none with
          | some (vst, isAttempt) =>
            (ID.verify2 p impl vk vst z).map fun b =>
              (encBit (b == encBit true),
                { s with verifiers := s.verifiers.set j none,
                         won := s.won || (isAttempt && b == encBit true) })
          | none => PMF.pure ([], s)
        | none => PMF.pure ([], s)
      | _ => PMF.pure ([], s) := rfl

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

end Channels

/-! ### Before the stopping point -/

/-- Before the attempt: no verifier instance, no attempt, nothing won. -/
def Inv0 (sr : RState) : Prop :=
  sr.1.verifiers = [] ∧ sr.1.won = false ∧ sr.1.attempts = 0

theorem orec_inv0 (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool) (q : Q3)
    (sr : RState) (h : Inv0 sr) (hs : stopQ q sr = false) :
    ∀ x ∈ (orec p impl vk sk q sr).support, Inv0 x.2 := by
  obtain ⟨i, w⟩ := q
  obtain ⟨s, r⟩ := sr
  obtain ⟨h1, h2, h3⟩ := h
  intro x hx
  rw [orec, PMF.support_map] at hx
  obtain ⟨as, has, rfl⟩ := hx
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [odir_zero, PMF.mem_support_pure_iff] at has
    subst has
    exact ⟨h1, h2, h3⟩
  · have himp : s.impersonating = false := by simpa [stopQ] using hs
    have hm : ID.mayOpenVerifier ID.Attack.direct s = false := by
      simp [ID.mayOpenVerifier, himp, ID.Attack.direct]
    rw [odir_one, hm, if_neg (by simp), PMF.mem_support_pure_iff] at has
    subst has
    exact ⟨h1, h2, h3⟩
  · rw [odir_two] at has
    simp only at h1
    have hg : ∀ j, s.verifiers.getD j none = none := fun j => by rw [h1]; rfl
    split at has
    · split at has
      · rw [hg] at has
        rw [PMF.mem_support_pure_iff] at has; subst has; exact ⟨h1, h2, h3⟩
      · rw [PMF.mem_support_pure_iff] at has; subst has; exact ⟨h1, h2, h3⟩
    · rw [PMF.mem_support_pure_iff] at has; subst has; exact ⟨h1, h2, h3⟩

/-- A run that never reaches the attempt is lost. -/
theorem won_of_inl (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool)
    (prog : Split.Prog Q3 (List Bool) (List Bool)) (x : List Bool × RState)
    (hx : Sum.inl x ∈ (Split.splitRun (orec p impl vk sk) stopQ prog ({}, none)).support) :
    winW x = false := by
  have h := Split.support_split_inv (orec p impl vk sk) stopQ Inv0 (orec_inv0 p impl vk sk) prog
    ({}, none) ⟨rfl, rfl, rfl⟩ _ hx
  exact h.2.1

/-- The stopping points satisfy `Inv0` and the stopping test. -/
theorem inv_of_inr (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool)
    (prog : Split.Prog Q3 (List Bool) (List Bool)) (q : Q3) (sr : RState)
    (k : List Bool → Split.Prog Q3 (List Bool) (List Bool))
    (hx : Sum.inr (q, sr, k) ∈ (Split.splitRun (orec p impl vk sk) stopQ prog ({}, none)).support) :
    Inv0 sr ∧ stopQ q sr = true :=
  Split.support_split_inv (orec p impl vk sk) stopQ Inv0 (orec_inv0 p impl vk sk) prog
    ({}, none) ⟨rfl, rfl, rfl⟩ _ hx

/-! ### At the stopping point: a uniform challenge -/

theorem uniformWord_eq (ℓ : ℕ) :
    uniformWord ℓ = (Probability.PMF.uniformOfFintype (Chal ℓ)).map List.ofFn := rfl

/-- **At the attempt the challenger draws a uniform `c ∈ {0,1}^ℓ`**, answers `(j, c)` and stores
`vst = (u_t, c)`. -/
theorem orec_stop {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}
    (hl : Laws P p ℓ t impl) (vk sk : List Bool) (q : Q3) (sr : RState) (h : Inv0 sr)
    (hs : stopQ q sr = true) :
    orec p impl vk sk q sr =
      (Probability.PMF.uniformOfFintype (Chal ℓ)).map fun c => (ansF q sr c, updF q sr c) := by
  obtain ⟨i, w⟩ := q
  obtain ⟨s, r⟩ := sr
  obtain ⟨h1, h2, h3⟩ := h
  simp only [stopQ, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨rfl, himp⟩ := hs
  have hm : ID.mayOpenVerifier ID.Attack.direct s = true := by
    simp only at h1 h3
    simp [ID.mayOpenVerifier, himp, ID.Attack.direct, h3, ID.GameState.attemptPending, h1]
  rw [orec, odir_one, hm, if_pos rfl, hl.verify1, uniformWord_eq, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  refine congrArg (fun f => PMF.map f (Probability.PMF.uniformOfFintype (Chal ℓ)))
    (funext fun c => ?_)
  simp only [Function.comp_apply, ansF, updF, himp, if_true]
  have h12 : ¬ ((1 : Fin 3) = 2) := by decide
  simp [h12]

/-! ### After the stopping point -/

/-- After the attempt `(u_t, c)` was opened for `vk = g^α`: no other instance can be opened, the
only instance is the attempt, and a win records an accepting response. -/
def InvPost (P : ZpParams) (α : ℕ) (u cw : List Bool) (sr : RState) : Prop :=
  sr.1.impersonating = true ∧ sr.1.attempts ≠ 0 ∧
    (∀ j e, sr.1.verifiers.getD j none = some e → e = (vstOf u cw, true)) ∧
    (sr.1.won = true → ∃ z, sr.2 = some z ∧ Acc P (Schnorr.gen P ^ α).val u cw z)

theorem getD_set_none {β : Type} (l : List (Option β)) (i j : ℕ) (e : β)
    (h : (l.set i none).getD j none = some e) : l.getD j none = some e := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set] at h
  rw [List.getD_eq_getElem?_getD]
  split_ifs at h with hij <;> first | simp at h | exact h

theorem orec_post {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}
    (hl : Laws P p ℓ t impl) (α : ℕ) (u cw : List Bool) (hcw : cw.length = ℓ) (q : Q3)
    (sr : RState) (h : InvPost P α u cw sr) :
    ∀ x ∈ (orec p impl (vkOf P α) (sc P α) q sr).support, InvPost P α u cw x.2 := by
  obtain ⟨i, w⟩ := q
  obtain ⟨s, r⟩ := sr
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro x hx
  rw [orec, PMF.support_map] at hx
  obtain ⟨as, has, rfl⟩ := hx
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [odir_zero, PMF.mem_support_pure_iff] at has
    subst has
    refine ⟨rfl, h2, h3, ?_⟩
    have h02 : ¬ ((0 : Fin 3) = 2) := by decide
    simpa [h02] using h4
  · have hm : ID.mayOpenVerifier ID.Attack.direct s = false := by
      simp only at h1 h2
      simp [ID.mayOpenVerifier, h1, ID.Attack.direct, h2]
    rw [odir_one, hm, if_neg (by simp), PMF.mem_support_pure_iff] at has
    subst has
    have h12 : ¬ ((1 : Fin 3) = 2) := by decide
    exact ⟨h1, h2, h3, by simpa [h12] using h4⟩
  · rw [odir_two] at has
    have hkeep : as = ([], s) → InvPost P α u cw
        (as.1, (as.2, if (2 : Fin 3) = 2 ∧ as.2.won = true ∧ s.won = false then some (zOf w)
          else r)).2 := by
      rintro rfl
      refine ⟨h1, h2, h3, fun hw => ?_⟩
      simp only at hw
      simp only [hw, Bool.true_eq_false, and_false, if_false]
      exact h4 hw
    split at has
    · rename_i jw z hd
      split at has
      · rename_i j _
        split at has
        · rename_i vst isAtt he
          obtain ⟨rfl, rfl⟩ : vst = vstOf u cw ∧ isAtt = true := by
            have := h3 j _ he; simp only [Prod.mk.injEq] at this; exact this
          rw [PMF.support_map] at has
          obtain ⟨b, hb, rfl⟩ := has
          refine ⟨h1, h2, fun j' e he' => h3 j' e (getD_set_none _ _ _ _ he'), fun hw => ?_⟩
          simp only at hw ⊢
          by_cases hs : s.won = true
          · have hs' : ¬ (s.won = false) := by simp [hs]
            simp only [hs', and_false, if_false]
            exact h4 hs
          · have hs' : s.won = false := by simpa using hs
            rw [hs', Bool.false_or] at hw
            simp only [Bool.true_and, beq_iff_eq] at hw
            have hacc := (hl.verify2 α u cw z hcw b hb).mp hw
            have hz : zOf w = z := by rw [zOf, hd]
            refine ⟨z, ?_, hacc⟩
            simp [hs', hw, hz]
        · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)
      · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)
    · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)

/-- The state right after the attempt satisfies `InvPost`. -/
theorem post_of_upd {P : ZpParams} {ℓ : ℕ} (α : ℕ) (q : Q3) (sr : RState) (h : Inv0 sr)
    (hs : stopQ q sr = true) (c : Chal ℓ) :
    InvPost P α q.2 (List.ofFn c) (updF q sr c) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [stopQ, Bool.and_eq_true, decide_eq_true_eq] at hs
  refine ⟨hs.2, by simp [updF], fun j e he => ?_, fun hw => ?_⟩
  · simp only [updF, h1, List.nil_append] at he
    rcases j with _ | j
    · simpa using he.symm
    · simp at he
  · simp [updF, h2] at hw

/-- **Every winning continuation records an accepting response** for the stopping commitment
`u_t = q.2` and the challenge `c`. -/
theorem acc_of_answer {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}
    (hl : Laws P p ℓ t impl) (α : ℕ) (prog : Split.Prog Q3 (List Bool) (List Bool)) (q : Q3)
    (sr : RState) (k : List Bool → Split.Prog Q3 (List Bool) (List Bool))
    (hx : Sum.inr (q, sr, k) ∈
      (Split.splitRun (orec p impl (vkOf P α) (sc P α)) stopQ prog ({}, none)).support)
    (c : Chal ℓ) (x : List Bool × RState)
    (hxs : x ∈ (Split.answer (orec p impl (vkOf P α) (sc P α)) ansF updF
      (Sum.inr (q, sr, k)) c).support) (hw : winW x = true) :
    ∃ z, x.2.2 = some z ∧ Acc P (Schnorr.gen P ^ α).val q.2 (List.ofFn c) z := by
  obtain ⟨h0, hs⟩ := inv_of_inr p impl _ _ prog q sr k hx
  have hpost := Split.support_runWith_inv (orec p impl (vkOf P α) (sc P α))
    (InvPost P α q.2 (List.ofFn c)) (orec_post hl α q.2 (List.ofFn c) (by simp))
    (k (ansF q sr c)) (updF q sr c) (post_of_upd α q sr h0 hs c) x hxs
  exact hpost.2.2.2 hw

end SchnorrID
end Foundations
