import Definitions.Def_Foundations_ConversationHybridTest

/-! # Precision loss of a compiled hybrid with an ideal supplied challenge

Only the locally generated transcripts contribute error. The law of the
supplied challenge is identical in the two games and may depend on the key. -/
namespace Foundations.ConversationHybridError
open Cslib Probability.PMF SigabaNeo ConversationBatch
open TranscriptHybrid (draws)
variable {K V A B : Type} [Fintype K] [Fintype V] [Fintype A] [Fintype B]

theorem mix (μ : PMF A) (f g : A → PMF B) (e : ℝ) (h : ∀ a,dist (f a) (g a) ≤ e) :
    dist (μ.bind f) (μ.bind g) ≤ e := by
  have project (F : A → PMF B) :
      (μ.bind (fun a => (F a).map (a,·))).map Prod.snd = μ.bind F := by
    rw [PMF.map_bind]
    congr 1; funext a; exact (PMF.map_comp ..).trans (PMF.map_id _)
  calc _ ≤ dist (μ.bind fun a => (f a).map (a,·)) (μ.bind fun a => (g a).map (a,·)) := by
            simpa only [project] using dist_map_le (μ.bind fun a => (f a).map (a,·))
              (μ.bind fun a => (g a).map (a,·)) Prod.snd
       _ = _ := dist_bind_pair μ f g
       _ ≤ ∑ a, (μ a).toReal * e := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
       _ = e := by rw [←Finset.sum_mul,sum_toReal,one_mul]

theorem block (μ ν : PMF V) (n : ℕ) (f g : List V → PMF B) (e h : ℝ)
    (close : dist μ ν ≤ e) (post : ∀ l,dist (f l) (g l) ≤ h) :
    dist (draws μ n f) (draws ν n g) ≤ n*e+h := by
  induction n generalizing f g with
  | zero => simpa [draws] using post []
  | succ n ih =>
    simp only [draws]
    let F := fun v => draws μ n (fun vs => f (v::vs))
    let G := fun v => draws ν n (fun vs => g (v::vs))
    calc _ ≤ dist (μ.bind F) (ν.bind F) + dist (ν.bind F) (ν.bind G) := dist_triangle .. 
         _ ≤ e + (n*e+h) := add_le_add ((dist_bind_le ..).trans close)
            (mix ν F G _ (fun v => ih _ _ (fun l => post (v::l))))
         _ = _ := by push_cast; ring

theorem comparison (keys : PMF K) (R S R₀ S₀ oracle : K → PMF V) (finish : K → List V → PMF Bool)
    (i j : ℕ) (e f : ℝ) (hr : ∀ k,dist (R k) (R₀ k) ≤ e) (hs : ∀ k,dist (S k) (S₀ k) ≤ f) :
    dist (TranscriptHybrid.one keys R S finish oracle i j)
      (TranscriptHybrid.one keys R₀ S₀ finish oracle i j) ≤ i*e+j*f := by
  apply mix
  intro k
  apply block _ _ _ _ _ _ _ (hr k)
  intro xs
  apply mix
  intro v
  simpa only [add_zero] using block (S k) (S₀ k) j
    (fun ys => finish k (xs++v::ys)) _ f 0 (hs k) (fun _ => dist_self _ |>.le)

theorem advantage (keys : PMF K) (R S R₀ S₀ : K → PMF V) (finish : K → List V → PMF Bool)
    (i j : ℕ) (e f δ : ℝ) (hr : ∀ k,dist (R k) (R₀ k) ≤ e) (hs : ∀ k,dist (S k) (S₀ k) ≤ f)
    (native : |(TranscriptHybrid.one keys R S finish R₀ i j true).toReal -
      (TranscriptHybrid.one keys R S finish S₀ i j true).toReal| ≤ δ) :
    TranscriptHybrid.advantage keys R₀ S₀ finish i j ≤ δ + 2*(i*e+j*f) := by
  have p (O : K → PMF V) := abs_toOuterMeasure_toReal_sub_le_dist
    (TranscriptHybrid.one keys R S finish O i j) (TranscriptHybrid.one keys R₀ S₀ finish O i j) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at p
  have x := (p R₀).trans (comparison keys R S R₀ S₀ R₀ finish i j e f hr hs)
  have y := (p S₀).trans (comparison keys R S R₀ S₀ S₀ finish i j e f hr hs)
  unfold TranscriptHybrid.advantage
  apply abs_le.mpr
  obtain ⟨x₁,x₂⟩ := abs_le.mp x
  obtain ⟨y₁,y₂⟩ := abs_le.mp y
  obtain ⟨z₁,z₂⟩ := abs_le.mp native
  constructor <;> linarith

end Foundations.ConversationHybridError
