import Definitions.Def_Foundations_Impl_GGM_RedEnc

/-!
# The handler of the GGM reduction (Theorem 4.10): a closed machine and generic plumbing

`GGM.HandlerSpec` (`Def_Foundations_Impl_GGM_RedEnc`) asks for handler routines realizing the
simulated challenger `hO` on the encoded states `encRSt`. This file splits it into two independent
parts:

* `RoutineSpec c d` (**generic plumbing**, not specific to GGM): every closed machine `M` that maps
  `encodeTuple [C, enc st]` (`|C| ≤ L + 1`, `st` in a set `P` of states with `|enc st| ≤ E`) to
  `encodeTuple [answer, enc st']` with a law `F C st` gives a handler routine (on the inlining
  layout: query, answer, state) that realizes `F (q.take (L + 1)) st` on every query `q` within
  `c (L + E + cost M + 1)^d` steps — independent of `|q|`: the routine only reads the first `L + 1`
  bits of the query — with `linDescFactor ≤ c (L + E + cost M + 1)^d`;
* `HandlerMachineSpec p ℓ t₁ c d` (**the closed machine**): for every `g` computing `f` and every
  capacity `N`, a closed machine mapping `encodeTuple [C, encRSt st]` (`|C| ≤ ℓ + 1`, `st` reachable)
  to the law of `hO (0, C) st`, with `cost ≤ c (cost g · (N + 1))^d`;
* `hO_take`: `hO` reads only the first `ℓ + 1` bits of a query;
* `handlerSpec_of_specs`: the two give `HandlerSpec`.

The two specifications are the theorem nodes `Foundations.GGM.routine_of_machine` and
`Foundations.GGM.handlerMachine_exists`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Foundations.GGM

open SigabaNeo SigabaNeo.Inline Cslib

/-- **The simulated challenger reads only the first `ℓ + 1` bits of a query.** -/
theorem hO_take (n : ℕ) (f : List Bool → List Bool) (ell : ℕ) (o : Fin 1) (q : List Bool)
    (st : RSt) : hO n f ell (o, q) st = hO n f ell (o, q.take (ell + 1)) st := by
  by_cases h : q.length ≤ ell + 1
  · rw [List.take_of_length_le h]
  · have h1 : q.length ≠ ell := by omega
    have h2 : (q.take (ell + 1)).length ≠ ell := by rw [List.length_take]; omega
    unfold hO
    simp only [if_neg h1, if_neg h2]

/-- **Generic plumbing**: a closed machine on `encodeTuple [C, enc st]` gives a handler routine. -/
def RoutineSpec (c d : ℕ) : Prop :=
  ∀ (L E : ℕ) (M : Machine) {σ : Type} (enc : σ → List Bool) (P : σ → Prop)
    (F : List Bool → σ → PMF (List Bool × σ)),
    (∀ st, P st → (enc st).length ≤ E) →
    (∀ C st, C.length ≤ L + 1 → P st →
      M.run (encodeTuple [C, enc st]) = (F C st).map (fun y => encodeTuple [y.1, enc y.2])) →
    ∃ (m : ℕ) (H : Routine (m + 3)),
      (∀ q st, P st → H.RunsIn (c * (L + E + M.cost + 1) ^ d) (layout q [] (enc st))
        ((F (q.take (L + 1)) st).map (fun y => layout q y.1 (enc y.2)))) ∧
      linDescFactor (fun _ : Fin 1 => H) ≤ c * (L + E + M.cost + 1) ^ d

/-- **The closed handler machine** of the GGM reduction, one per capacity. -/
def HandlerMachineSpec (p : PRG.Params) (ell t1 c d : ℕ) : Prop :=
  ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
    (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
    ∀ N : ℕ, ∃ M : Machine,
      (∀ C st, C.length ≤ ell + 1 → Good p ell t1 N st →
        M.run (encodeTuple [C, encRSt st]) =
          (hO p.seedLen f ell (0, C) st).map (fun y => encodeTuple [y.1, encRSt y.2])) ∧
      M.cost ≤ c * (PRG.cost g * (N + 1)) ^ d

theorem encBound_le (p : PRG.Params) (ell t1 N : ℕ) :
    encBound p ell t1 N ≤ (2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * (2 * entBound p ell + 1) + 6) *
      (N + 1) := by
  unfold encBound
  set B' := 2 * entBound p ell + 1
  have h1 : (4 + 2 * B') * N ≤ (2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * B' + 6) * N :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * B' + 6) * (N + 1) =
      (2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * B' + 6) * N + (2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * B' + 6) := by
    ring
  have h3 : 4 * N + 2 * (N * B') = (4 + 2 * B') * N := by ring
  omega

/-- **The two specifications give the handler specification.** -/
theorem handlerSpec_of_specs (p : PRG.Params) (ell t1 : ℕ) {c₁ d₁ c₂ d₂ : ℕ}
    (hR : RoutineSpec c₁ d₁) (hM : HandlerMachineSpec p ell t1 c₂ d₂) :
    ∃ c d : ℕ, HandlerSpec p ell t1 c d := by
  set cE := 2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * (2 * entBound p ell + 1) + 6
  set K := ell + cE + c₂ + 1
  refine ⟨c₁ * K ^ d₁ + c₁, (d₂ + 1) * d₁, fun g f hf hfl => ?_⟩
  have hMN := fun N => hM g f hf hfl N
  choose M hMlaw hMcost using hMN
  have hRN := fun N => hR ell (encBound p ell t1 N) (M N) encRSt (Good p ell t1 N)
    (fun C st => hO p.seedLen f ell (0, C) st)
    (fun st hs => length_encRSt_le p ell t1 N st hs) (fun C st hC hs => hMlaw N C st hC hs)
  choose m H hruns hlin using hRN
  have hγ : 1 ≤ PRG.cost g := one_le_prgCost g
  -- the common bound
  have hB : ∀ N, ell + encBound p ell t1 N + (M N).cost + 1 ≤
      K * (PRG.cost g * (N + 1)) ^ (d₂ + 1) := by
    intro N
    set Y := PRG.cost g * (N + 1)
    have hY : N + 1 ≤ Y := Nat.le_mul_of_pos_left _ hγ
    have hY1 : 1 ≤ Y := by omega
    have hYp : Y ≤ Y ^ (d₂ + 1) := by
      calc Y = Y ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_mono_exp hY1 (by omega)
    have h1 : 1 ≤ Y ^ (d₂ + 1) := Nat.one_le_pow _ _ hY1
    have h2 : encBound p ell t1 N ≤ cE * Y ^ (d₂ + 1) :=
      (encBound_le p ell t1 N).trans (Nat.mul_le_mul_left _ (hY.trans hYp))
    have h3 : (M N).cost ≤ c₂ * Y ^ (d₂ + 1) :=
      (hMcost N).trans (Nat.mul_le_mul_left _ (pow_mono_exp hY1 (by omega)))
    have h4 : ell + 1 ≤ (ell + 1) * Y ^ (d₂ + 1) := Nat.le_mul_of_pos_right _ h1
    calc ell + encBound p ell t1 N + (M N).cost + 1
        ≤ (ell + 1) * Y ^ (d₂ + 1) + cE * Y ^ (d₂ + 1) + c₂ * Y ^ (d₂ + 1) := by omega
      _ = K * Y ^ (d₂ + 1) := by ring
  have hpow : ∀ N, c₁ * (ell + encBound p ell t1 N + (M N).cost + 1) ^ d₁ ≤
      (c₁ * K ^ d₁ + c₁) * (PRG.cost g * (N + 1)) ^ ((d₂ + 1) * d₁) := by
    intro N
    calc c₁ * (ell + encBound p ell t1 N + (M N).cost + 1) ^ d₁
        ≤ c₁ * (K * (PRG.cost g * (N + 1)) ^ (d₂ + 1)) ^ d₁ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hB N) d₁)
      _ = c₁ * K ^ d₁ * (PRG.cost g * (N + 1)) ^ ((d₂ + 1) * d₁) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (c₁ * K ^ d₁ + c₁) * (PRG.cost g * (N + 1)) ^ ((d₂ + 1) * d₁) :=
          Nat.mul_le_mul_right _ (by omega)
  refine ⟨m, fun N _ => H N, fun N => c₁ * (ell + encBound p ell t1 N + (M N).cost + 1) ^ d₁, 0,
    ?_, hpow, by omega, fun N => (hlin N).trans (hpow N)⟩
  intro N o q st hs
  have h := hruns N q st hs
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho
  show (H N).RunsIn _ _ _
  rw [hO_take p.seedLen f ell 0 q st]
  exact h.mono (by simp)

end Foundations.GGM
