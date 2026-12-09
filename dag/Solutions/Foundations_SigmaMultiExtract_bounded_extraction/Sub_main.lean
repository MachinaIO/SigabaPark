import Definitions.Def_Foundations_SigmaMultiExtract

open Foundations.SigmaMultiExtract Foundations.SigmaCompose Foundations.SigmaSchedule
variable {C X Y T Z : Type} [Fintype C] [Nonempty C] [DecidableEq C] {B K : ℕ} (P : Protocol C X Y T Z) (A : Strategy C Y T Z B)

/-- Theorem 19.24. The extractor uses a trace of at most K replays, every output is valid, and the probability of missing any selected accepting position is at most θ. -/
theorem solution (hs : P.Sound) (hk : K ≤ Fintype.card C) (hp : 0 < K) (θ : ℝ) (budget : (2:ℝ)*B ≤ K*θ) :
    (∀ h v, (trace (K:=K) (ok P A) h v).length ≤ K) ∧
    (∀ h v j x, output (K:=K) P A h v j = some x → P.rel x (qt A h j).1) ∧
    avg (fun p : (Fin B → C) × (Fin B → Fin K → C) => if failed P A p.1 p.2 then (1:ℝ) else 0) ≤ θ := by
  exact ⟨trace_le _,valid P A hs,failure_bound P A hk hp θ budget⟩
