import Definitions.Def_Foundations_ConversationQueueCost
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.Product

/-! # Realization of the single-conversation hybrid test and its sampling error -/
namespace Foundations.ConversationHybridTest
open Cslib SigabaNeo ConversationBatch Probability.PMF
open TranscriptHybrid (draws)
variable {K V Y : Type}

private theorem transport (μ : PMF V) (e : V → W) (n : ℕ) (k : List W → PMF Y) :
    draws (μ.map e) n k = draws μ n (fun vs => k (vs.map e)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [draws,PMF.bind_map,Function.comp_def,ih,List.map_cons]

private theorem post (μ : PMF V) (n : ℕ) {Z : Type} (f : List V → PMF Y) (g : Y → Z) :
    (draws μ n f).map g = draws μ n (fun vs => (f vs).map g) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [draws,PMF.map_bind,ih]

private theorem exchange (μ ν : PMF V) (n : ℕ) (k : List V → V → PMF Y) :
    ν.bind (fun v => draws μ n (fun xs => k xs v)) = draws μ n (fun xs => ν.bind (k xs)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [draws]
    rw [PMF.bind_comm]
    congr 1; funext a; exact ih (fun xs => k (a::xs))

theorem congr_length (μ : PMF V) (n : ℕ) (f g : List V → PMF Y)
    (h : ∀ l, l.length = n → f l = g l) : draws μ n f = draws μ n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [draws]
    congr 1; funext v; apply ih; intro l hl; apply h; simp [hl]

noncomputable def test (keys : PMF K) (kword : K → W) (vword : V → W) (oracle : K → PMF V)
    (B : Machine) (read : W → Bool) :=
  keys.bind fun k => (oracle k).bind fun v => (B.run (encodeTuple [kword k,vword v])).map read

theorem one (keys : PMF K) (kw : K → W) (vw : V → W) (real sim oracle : K → PMF V)
    (R S D : Machine) (F i j : ℕ) (read : W → Bool) (finish : K → List V → PMF Bool)
    (hr : R.time ≤ F) (hs : S.time ≤ F) (hk : ∀ k,(kw k).length ≤ F) (hv : ∀ v,(vw v).length ≤ F)
    (runR : ∀ k,R.run (kw k) = (real k).map vw) (runS : ∀ k,S.run (kw k) = (sim k).map vw)
    (runD : ∀ k v (a b : List V), a.length=i → b.length=j → (D.run (encodeTuple ([kw k,vw v]++a.map vw++b.map vw))).map read =
      finish k (a++v::b)) :
    test keys kw vw oracle (ConversationQueue.machine R S D F i j) read =
    TranscriptHybrid.one keys real sim finish oracle i j := by
  unfold test TranscriptHybrid.one
  congr 1; funext k
  simp only [ConversationQueue.law _ _ _ _ _ _ _ _ hr hs (hk k) (hv _),runR,runS,post,transport]
  rw [exchange]
  apply congr_length
  intro a ha
  congr 1; funext v
  apply congr_length
  intro b hb
  exact runD k v a b ha hb

theorem tuple_error [Fintype V] (actual ideal : PMF V) (Q : ℕ) (test : (Fin Q → V) → PMF Bool)
    (ε : ℝ) (h : dist actual ideal ≤ ε) :
    |((iid actual Q).bind test true).toReal-((iid ideal Q).bind test true).toReal| ≤ Q*ε :=
  (abs_bind_apply_toReal_sub_le_dist _ _ _ true).trans
    ((dist_iid_le ..).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Q)))

end Foundations.ConversationHybridTest
