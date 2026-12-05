import Definitions.Def_Foundations_CramerShoup_Reductions

/-!
# The Cramer–Shoup scheme `E_CS`: the attack game is Game 1

Boneh–Shoup (v0.6), proof of Theorem 12.9, Game 0 and Game 1 (Fig. 12.3, (12.21)): Experiment `b`
of the 1CCA attack game (`PKE.ccaExp … true b`, Definition 12.2) against an implementation with the
laws of `E_CS` is the game `game C b A D D (gDH C) D (kReal C) (dqReal C) badNone`, in which the
challenger draws `β` and the symmetric key at initialization, computes `z = f(v, w)` and
`z' = f'(v, w, ρ)` with the secret key, and answers decryption queries with the challenge prefix
by `D_s(k, ·)` (`real_eq_game`).

* `hE_mul`, `h12E_mul`: `h^β = f(g^β, u^β)` and `(h₁ h₂^ρ)^β = f'(g^β, u^β, ρ)` (projectivity,
  (12.14), (12.17)), as identities of exponents mod `q`.
* `decAns_real`: with a key `k` from `H(v, f(v, w))`, answering a query with the challenge prefix
  by `D_s(k, ·)` is the real decryption.
* The proof is the relational one-shot factoring `CSKit.runWith_factor_rel`: the single drawing
  query is the first well-formed encryption query.
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

theorem hE_mul (α : ℕ) (R : Rest) (β : ℕ) :
    hE C α R * β % C.P.q = fE C R β (α * β % C.P.q) := by
  unfold hE fE
  exact (ZMod.natCast_eq_natCast_iff' _ _ C.P.q).mp (by push_cast [ZMod.natCast_mod]; ring)

theorem h12E_mul (α : ℕ) (R : Rest) (β ρ : ℕ) :
    (h1E C α R + ρ * h2E C α R) * β % C.P.q = fpE C R β (α * β % C.P.q) ρ := by
  unfold h1E h2E fpE
  exact (ZMod.natCast_eq_natCast_iff' _ _ C.P.q).mp (by push_cast [ZMod.natCast_mod]; ring)

theorem dlogOf_elt (hv : C.P.Valid) {a : ℕ} (ha : a < C.P.q) : dlogOf C (C.P.elt a) = a := by
  have h : ∃ x, x < C.P.q ∧ C.P.elt x = C.P.elt a := ⟨a, ha, rfl⟩
  unfold dlogOf
  rw [dif_pos h]
  have hs := Nat.find_spec h
  exact ElGamal.elt_injOn C.P hv hs.1 ha hs.2

theorem InG_elt {a : ℕ} (ha : a < C.P.q) : InG C (C.P.elt a) := ⟨a, ha, rfl⟩

/-- With a key `k` from `H(v, f(v, w))`, the answers of the games with the real rule are the real
decryption. -/
theorem decAns_real (hv : C.P.Valid) (R : Rest) {β γ : ℕ} (hβ : β < C.P.q) (hγ : γ < C.P.q)
    {k : List Bool} (hk : k ∈ (kReal C R β γ).support) (ĉ : List Bool) :
    decAns C (C.P.elt β) (C.P.elt γ) (zpOf C R β γ) k (csDec C R) ĉ = csDec C R ĉ := by
  unfold decAns
  split_ifs with h
  · have hd := Classical.choose_spec h
    generalize Classical.choose h = c at hd ⊢
    symm
    unfold csDec
    rw [hd]
    simp only
    rw [if_pos ⟨InG_elt C hβ, InG_elt C hγ⟩]
    unfold decCore
    rw [dlogOf_elt C hv hβ, dlogOf_elt C hv hγ, if_pos (show zpOf C R β γ = C.P.elt (fpE C R β γ (rhoOf C R.s (C.P.elt β) (C.P.elt γ))) from rfl)]
    obtain ⟨k₀, hk₀⟩ := kdf_pure C (C.P.elt β) (C.P.elt (fE C R β γ))
    unfold kReal at hk
    rw [hk₀, PMF.support_pure, Set.mem_singleton_iff] at hk
    rw [hk₀, PMF.pure_bind, hk]
  · rfl

/-- The encryption answers of the attack game and of the games are both well formed or both
not. -/
theorem encAnswer_cases (b : Bool) (pk q : List Bool) (impl : Impl PKE.sig) :
    (PKE.encAnswer C.p impl b pk q = none ∧ ∀ v w z' k, encAns C b v w z' k q = none) ∨
      ∃ m, PKE.IsMsg C.p m ∧ PKE.encAnswer C.p impl b pk q = some (PKE.enc C.p impl pk m) ∧
        ∀ v w z' k, encAns C b v w z' k q =
          some ((AE.enc C.pC C.e k m).map fun c => encodeTuple [v, w, z', c]) := by
  unfold PKE.encAnswer encAns
  rcases hq : decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
  · exact Or.inl ⟨rfl, fun _ _ _ _ => rfl⟩
  · exact Or.inl ⟨rfl, fun _ _ _ _ => rfl⟩
  · exact Or.inl ⟨rfl, fun _ _ _ _ => rfl⟩
  · simp only
    by_cases hm : PKE.IsMsg C.p m₀ ∧ PKE.IsMsg C.p m₁ ∧ m₀.length = m₁.length
    · refine Or.inr ⟨if b then m₁ else m₀, by cases b <;> simp [hm.1, hm.2.1], ?_, ?_⟩
      · rw [if_pos hm]
      · intro v w z' k; rw [if_pos hm]
    · exact Or.inl ⟨by rw [if_neg hm], fun _ _ _ _ => by rw [if_neg hm]⟩
  · exact Or.inl ⟨rfl, fun _ _ _ _ => rfl⟩

/-- **Game 0 is Game 1** (12.21): the 1CCA experiment `b` against an implementation with the laws
of `E_CS` is the game with `γ = αβ`, `k ← H(v, f(v, w))` and the real decryption, up to forgetting
the flag. -/
theorem real_eq_game (hv : C.P.Valid) {impl : Impl PKE.sig} {D : PMF ℕ} {st : ℕ → Rest → List Bool}
    (hl : Laws C impl D st) (hD : ∀ a ∈ D.support, a < C.P.q) (b : Bool) (A : Machine 2) :
    PKE.ccaExp C.p impl true b A =
      (game C b A D D (gDH C) D (kReal C) (dqReal C) badNone).map proj := by
  have hq : 0 < C.P.q := hv.2.1.pos
  unfold PKE.ccaExp game gDH
  rw [hl.keyGen, PMF.bind_bind]
  simp only [PMF.bind_map, PMF.map_bind, PMF.pure_bind, Function.comp_def]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α hα => ?_
  rw [PMF.bind_comm D (restLaw C D)]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun R hR => ?_
  -- the drawn randomness: `β` and the symmetric key
  let ν : PMF (ℕ × List Bool) :=
    D.bind fun β => (kReal C R β (α * β % C.P.q)).map fun k => (β, k)
  let F : ℕ × List Bool → Fin 2 × List Bool → StateT (List (List Bool) × Bool) PMF (List Bool) :=
    fun r => hybO C b (C.P.elt r.1) (C.P.elt (α * r.1 % C.P.q)) (zpOf C R r.1 (α * r.1 % C.P.q))
      r.2 (dqReal C α R r.1 (α * r.1 % C.P.q)) (badNone α R r.1 (α * r.1 % C.P.q))
  let O' : ℕ × List Bool → Fin 2 × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
    fun r q s => (F r q (s, false)).map proj
  have hνsupp : ∀ r ∈ ν.support, r.1 < C.P.q ∧ r.2 ∈ (kReal C R r.1 (α * r.1 % C.P.q)).support := by
    intro r hr
    simp only [ν, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr
    obtain ⟨β, hβ, k, hk, rfl⟩ := hr
    exact ⟨hD β hβ, hk⟩
  have hdec : ∀ r ∈ ν.support, ∀ ĉ, PKE.dec C.p impl (st α R) ĉ =
      decAns C (C.P.elt r.1) (C.P.elt (α * r.1 % C.P.q)) (zpOf C R r.1 (α * r.1 % C.P.q)) r.2
        (dqReal C α R r.1 (α * r.1 % C.P.q)) ĉ := by
    intro r hr ĉ
    rw [hl.dec α hα R hR]
    exact (decAns_real C hv R (hνsupp r hr).1 (Nat.mod_lt _ hq) (hνsupp r hr).2 ĉ).symm
  have hfac := CSKit.runWith_factor_rel ν
    (PKE.ccaOracle C.p impl true b (pkWord C α R) (st α R)) O' (fun s => s = [])
    (fun _ s => s ≠ []) ?post ?pre (A.machine.runOracle A.time (PKE.view C.p (pkWord C α R))) []
    rfl
  case post =>
    intro r hr s hs q
    have e : PKE.ccaOracle C.p impl true b (pkWord C α R) (st α R) q s = O' r q s := by
      simp only [O', F, PKE.ccaOracle, hybO]
      by_cases h0 : q.1 = PKE.encOp
      · simp [h0, hs, proj]
      · simp only [h0, if_false]
        by_cases h1 : q.2 ∈ s
        · simp [h1, proj]
        · simp only [h1, if_false, PMF.map_comp]
          rw [hdec r hr q.2]
          rfl
    refine ⟨e, fun y hy => ?_⟩
    unfold PKE.ccaOracle at hy
    split_ifs at hy with h0 h1 h2
    · simp at hy; rw [hy]; exact hs
    · exact absurd ⟨rfl, hs⟩ h1
    · simp at hy; rw [hy]; exact hs
    · simp only [PMF.support_map, Set.mem_image] at hy
      obtain ⟨x, -, rfl⟩ := hy
      exact hs
  case pre =>
    intro s hs q
    subst hs
    by_cases h0 : q.1 = PKE.encOp
    · rcases encAnswer_cases C b (pkWord C α R) q.2 impl with ⟨hn, hn'⟩ | ⟨m, hm, hs1, hs2⟩
      · left
        have e : ∀ r, O' r q [] = PKE.ccaOracle C.p impl true b (pkWord C α R) (st α R) q [] := by
          intro r
          simp only [O', F, PKE.ccaOracle, hybO, h0, if_true, hn, hn', proj]
          simp; rfl
        refine ⟨fun r _ => e r, fun y hy => ?_⟩
        simp only [PKE.ccaOracle, h0, if_true, hn] at hy
        simp at hy; rw [hy]
      · right
        refine ⟨?_, fun r _ y hy => ?_⟩
        · simp only [O', F, PKE.ccaOracle, hybO, h0, if_true, hs1, hs2]
          simp only [ne_eq, not_true_eq_false, and_false, if_false, List.nil_append, PMF.map_comp]
          rw [hl.enc α hα R hR m hm, PMF.map_bind, PMF.bind_bind]
          refine congrArg _ (funext fun β => ?_)
          unfold csEnc kReal
          rw [PMF.map_bind, PMF.bind_map, hE_mul]
          refine congrArg _ (funext fun k => ?_)
          simp only [PMF.map_comp, Function.comp_def, proj, zpOf, h12E_mul, List.nil_append]
        · simp only [O', F, hybO, h0, if_true, hs2] at hy
          simp only [ne_eq, not_true_eq_false, and_false, if_false, PMF.support_map,
            Set.mem_image] at hy
          obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hy
          simp [proj]
    · left
      have e : ∀ r ∈ ν.support,
          O' r q [] = PKE.ccaOracle C.p impl true b (pkWord C α R) (st α R) q [] := by
        intro r hr
        simp only [O', F, PKE.ccaOracle, hybO, h0, if_false, List.not_mem_nil, PMF.map_comp]
        rw [hdec r hr q.2]
        rfl
      refine ⟨e, fun y hy => ?_⟩
      simp only [PKE.ccaOracle, h0, if_false, List.not_mem_nil, PMF.support_map,
        Set.mem_image] at hy
      obtain ⟨x, -, rfl⟩ := hy
      rfl
  unfold Machine.runWith
  rw [hfac]
  simp only [ν, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun β => ?_)
  refine congrArg _ (funext fun k => ?_)
  unfold run Machine.runWith
  exact (CSKit.runWith_forget (O' (β, k)) (F (β, k))
    (fun q s f => hybO_proj C b _ _ _ k _ _ _ q s f) _ [] false).symm

/-- `Pr[b̂ = 1]` in the 1CCA experiment `b` is the probability of `b̂ = 1` in Game 1. -/
theorem outputsOne_real (hv : C.P.Valid) {impl : Impl PKE.sig} {D : PMF ℕ}
    {st : ℕ → Rest → List Bool} (hl : Laws C impl D st) (hD : ∀ a ∈ D.support, a < C.P.q)
    (b : Bool) (A : Machine 2) :
    outputsOne (PKE.ccaExp C.p impl true b A) =
      pr (game C b A D D (gDH C) D (kReal C) (dqReal C) badNone) win := by
  rw [real_eq_game C hv hl hD b A]
  unfold outputsOne prob pr
  rw [PMF.toOuterMeasure_map_apply]
  rfl

end CramerShoup

end Foundations
