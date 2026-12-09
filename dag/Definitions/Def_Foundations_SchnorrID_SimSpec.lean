import Definitions.Def_Foundations_SchnorrID_ClosedSim
import Definitions.Def_Foundations_StopSim

/-!
# Schnorr identification: the closed simulation from deterministic step conditions

Boneh–Shoup (v0.6), proof of Theorem 19.1 (pp. 757–760), under the satisfiable laws `LawsC`.
`Def_Foundations_SchnorrID_ClosedSim` asks (`ClosedSim`) for a coupling of the split run of an
impersonator `A : Machine 3` against the recording challenger with the stopped run of a closed
machine `N`, under which `N`'s continuation dominates the won data of `A`'s continuation. This file
reduces that probabilistic requirement to **step conditions** on `N` (`SimSpec`), through the
generic kit `Def_Foundations_StopSim`:

* before the attempt (`StopSim.PreSim`, against `recO (orec …) stopQ` with the stopping test
  `stopR stopQ`): a relation `Rel` between `A`'s configuration, clock and challenger state and
  `N`'s configuration and clock, preserved by every step of `A` (one step of `N` with the same coin,
  then coin-independent steps); at the attempt `N` reaches a state of `stop`;
* at the attempt (`StopS`): from the stopping configuration, for every challenge `c ∈ {0,1}^ℓ`,
  `ℓ` steps of `N` on the coins `c`, then coin-independent steps, reach a configuration related by
  `Rel2 c` to `A`'s configuration after the answer `ansF … c` and the challenger state `updFC … c`;
* after the attempt (`StopSim.PostSim`, against `orec …`): `Rel2 c` is preserved by every step of
  `A`, and when `A`'s run ends won with the recorded response `z`, every continuation of `N`
  outputs a word decoding to `(c, z)` (`wdec`).

**Main result** `closedSim_of_simSpec`: `SimSpec` gives `ClosedSim` (the coupling is
`StopSim.coupling_of_preSim`; the domination per coupled pair is `StopSim.dom_of_postSim`, for each
challenge, after `orec_stopC` and `resume_recO_inr`).

All conditions of `SimSpec` are deterministic (no probabilities), and before and after the attempt
the challenger answers by point masses (`recO_det`; after the attempt under `LawsC`).
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib Turing MultiTapeMachine RewindKit CoinLog StopSim
open scoped ENNReal

variable (P : ZpParams) (p : ID.Params) (impl : Impl ID.sig) (ℓ : ℕ)

/-- The input of the impersonator: the parameters and `vk = g^α`. -/
def inA (α : ℕ) : List Bool := encodeTuple [ID.paramsWord p, vkOf P α]

/-- The observation of a continuation after the attempt with challenge `c`: if won, the
challenge and the recorded response. -/
def gC {ℓ : ℕ} (c : Chal ℓ) (x : List Bool × RState) : Option (List Bool × List Bool) :=
  if x.2.1.won then some (List.ofFn c, x.2.2.getD []) else none

theorem wd_ansF {ℓ : ℕ} (q : Q3) (sr : RState) (c : Chal ℓ) (x : List Bool × RState) :
    wd (x.1, (x.2, some (ansF q sr c))) = gC c x := by
  simp only [wd, gC, chOf_ansF]

/-- **The attempt condition**: from the stopping configuration `c'` with `t'` steps left, for every
challenge `c`, `ℓ` steps of `N` on the coins `c` and then `n` coin-independent steps reach `c''`,
related by `Rel2 c` to `A`'s configuration after the answer `ansF qq st.1 c` (the continuation `k`)
and to the challenger state `updFC P qq st.1 c`. -/
def StopS {k n : ℕ} (A : Machine 3) (α : ℕ) (N : MultiTapePTM k Bool (Fin n))
    (Rel2 : Chal ℓ → Config A.tapes Bool (Fin A.states) (Fin 3) (inA P p α) → ℕ → RState →
      Config k Bool (Fin n) Empty (P.elt α) → ℕ → Prop)
    (qq : Q3) (st : RState × Option (List Bool))
    (kk : List Bool → Split.Prog Q3 (List Bool) (List Bool))
    (c' : Config k Bool (Fin n) Empty (P.elt α)) (t' : ℕ) : Prop :=
  ∀ c : Chal ℓ, ∃ (m : ℕ) (c'' : Config k Bool (Fin n) Empty (P.elt α)) (t'' : ℕ),
    t' = ℓ + (t'' + m) ∧
    DetPath N (fun _ => false) m (N.runClosedConfigFromCoins (List.ofFn c) c') c'' ∧
    ∃ (cA : Config A.tapes Bool (Fin A.states) (Fin 3) (inA P p α)) (f : ℕ),
      kk (ansF qq st.1 c) = progC A.machine f cA ∧ Rel2 c cA f (updFC P qq st.1 c) c'' t''

/-- **The step specification of a closed simulator** `N` (with stopping states `stop` and clock
`T`) of the impersonator `A` on `vk = g^α`, `N` started on `g^α`. -/
def SimSpec {k n : ℕ} (A : Machine 3) (α : ℕ) (N : MultiTapePTM k Bool (Fin n))
    (stop : Fin n → Bool) (T : ℕ) : Prop :=
  ∃ (Rel : Config A.tapes Bool (Fin A.states) (Fin 3) (inA P p α) → ℕ →
      RState × Option (List Bool) → Config k Bool (Fin n) Empty (P.elt α) → ℕ → Prop)
    (Rel2 : Chal ℓ → Config A.tapes Bool (Fin A.states) (Fin 3) (inA P p α) → ℕ → RState →
      Config k Bool (Fin n) Empty (P.elt α) → ℕ → Prop),
    Rel (A.machine.initialConfig (inA P p α)) A.time (({}, none), none)
      (N.initialConfig (P.elt α)) T ∧
    PreSim A.machine N stop (recO (orec p impl (vkOf P α) (sc P α)) stopQ) (stopR stopQ) Rel
      (StopS P p ℓ A α N Rel2) ∧
    ∀ c : Chal ℓ, PostSim A.machine N (orec p impl (vkOf P α) (sc P α)) (Rel2 c) (gC c)
      (fun y => wdec y.tapes.output)

variable {P p impl ℓ}

/-- **The step specification gives the closed simulation.** -/
theorem closedSim_of_simSpec {t : ℕ} (hl : LawsC P p ℓ t impl) (A : Machine 3) (α : ℕ) {k n : ℕ}
    (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
    (hs : SimSpec P p impl ℓ A α N stop T) :
    ClosedSim (recO (orec p impl (vkOf P α) (sc P α)) stopQ) (progOf p A (vkOf P α))
      (({}, none), none) N stop T (N.initialConfig (P.elt α)) := by
  obtain ⟨Rel, Rel2, hinit, hpre, hpost⟩ := hs
  obtain ⟨J, h1, h2, h3⟩ := coupling_of_preSim hpre A.time _ _ _ _ hinit
  rw [progC_init] at h1
  refine ⟨J, h1, h2, ?_⟩
  intro z hz v
  have hz1 : z.1 ∈ (Split.splitRun (recO (orec p impl (vkOf P α) (sc P α)) stopQ) (stopR stopQ)
      (progOf p A (vkOf P α)) (({}, none), none)).support := by
    rw [show progOf p A (vkOf P α) = A.machine.runOracle A.time (inA P p α) from rfl, ← h1,
      PMF.support_map]
    exact ⟨z, hz, rfl⟩
  have hS := h3 z hz
  obtain ⟨o, ⟨cN, t'⟩⟩ := z
  simp only at hz1 hS ⊢
  rw [splitRun_recO, PMF.support_map] at hz1
  obtain ⟨o', ho', rfl⟩ := hz1
  rcases o' with ⟨a, s⟩ | ⟨q, s, kk⟩
  · -- the run ended before the attempt: nothing is won
    simp only [liftO, Split.resume, PMF.pure_map, PMF.pure_apply]
    simp [wd]
  · obtain ⟨h0, hst⟩ := inv_of_inr p impl _ _ _ q s kk ho'
    have hSt := hS q (s, none) kk rfl
    simp only [liftO]
    rw [resume_recO_inr (orec p impl (vkOf P α) (sc P α)) stopQ q s kk hst,
      orec_stopC hl α (sc P α) q s h0 hst, PMF.bind_map, PMF.map_bind]
    -- the right side: the challenge coins, then the continuation
    have hc : ∀ c : Chal ℓ, ∃ (m : ℕ) (c'' : Config k Bool (Fin n) Empty (P.elt α)) (t'' : ℕ),
        t' = ℓ + (t'' + m) ∧
        DetPath N (fun _ => false) m (N.runClosedConfigFromCoins (List.ofFn c) cN) c'' ∧
        ∃ (cA : Config A.tapes Bool (Fin A.states) (Fin 3) (inA P p α)) (f : ℕ),
          kk (ansF q s c) = progC A.machine f cA ∧ Rel2 c cA f (updFC P q s c) c'' t'' := hSt
    have hR : contLaw N t' cN = (Probability.PMF.uniformOfFintype (Chal ℓ)).bind fun c =>
        contLaw N (t' - ℓ) (N.runClosedConfigFromCoins (List.ofFn c) cN) := by
      have ht : t' = ℓ + (t' - ℓ) := by
        obtain ⟨m, -, t'', h, -⟩ := hc (fun _ => false); omega
      conv_lhs => rw [ht]
      rw [contLaw_add, BitString.uniformList, PMF.bind_map]
      rfl
    rw [hR, PMF.map_bind]
    refine bind_le_bind _ _ _ _ _ fun c => ?_
    obtain ⟨m, c'', t'', ht, hd, cA, f, hk, hr⟩ := hc c
    rw [show t' - ℓ = t'' + m by omega, contLaw_detPath N _ t'' m _ _ hd]
    simp only [Function.comp_apply, PMF.map_comp]
    have hg : (wd ∘ fun x : List Bool × RState => (x.1, (x.2, some (ansF q s c)))) = gC c := by
      funext x; exact wd_ansF q s c x
    rw [hg, hk]
    exact dom_of_postSim (hpost c) f cA _ c'' t'' hr v

end SchnorrID
end Foundations
