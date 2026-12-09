import Definitions.Def_Foundations_TESLATimed
import CslibFrontier.Probability.PMF.Map

/-! # Adaptive timed TESLA broadcast over a hash chain

One private state persists across slots. At slot j the broadcaster obtains its
message, emits its tag, and the attacker commits a replacement. Only then
does the attacker see the key and choose the disclosure. Each receiver test
uses the genuine previously authenticated anchor. The experiment records
whether any slot accepted a different message. For the j-th MAC attacker,
the entire preceding transcript can be simulated from the leaked successor
alone by iterating the public chain function. -/
namespace Foundations.TESLAStream
open Cslib TESLA TESLATimed
variable {K M T State : Type}

structure Station (K M T State : Type) where
  start : K → ProbComp State
  choose : ℕ → State → K → ProbComp (M × State)
  replace : ℕ → State → T → ProbComp (Pending M T × State)
  disclose : ℕ → State → K → ProbComp (K × State)

noncomputable def round (f : K → K) (sign : K → M → ProbComp T) (A : Station K M T State)
    (slot : ℕ) (k : K) (s : State) : ProbComp (State × Record K M T) := do
  let (m,t) ← A.choose slot s (f k)
  let tag ← sign k m
  let (p,t') ← A.replace slot t tag
  let (claimed,t'') ← A.disclose slot t' k
  pure (t'',⟨m,p,claimed⟩)

noncomputable def history (f : K → K) (sign : K → M → ProbComp T)
    (verify : K → M → T → Bool) (A : Station K M T State) : ℕ → K → ProbComp (State × Bool)
  | 0,k => do let s ← A.start k; pure (s,false)
  | n+1,k => do
    let (s,earlier) ← history f sign verify A n (f k)
    let (s',r) ← round f sign A (n+1) k s
    pure (s',earlier || spoof f verify (n+1) k r)

noncomputable def target (f : K → K) (sign : K → M → ProbComp T)
    (verify : K → M → T → Bool) (A : Station K M T State) (n : ℕ) : Adversary K M T State where
  choose successor := do
    let (s,_) ← history f sign verify A n successor
    A.choose (n+1) s successor
  replace := A.replace (n+1)
  disclose s k := Prod.fst <$> A.disclose (n+1) s k

noncomputable def joint (f : K → K) (sign : K → M → ProbComp T)
    (verify : K → M → T → Bool) (A : Station K M T State) (n : ℕ) (k : K) := do
  let (s,earlier) ← history f sign verify A n (f k)
  let (_,r) ← round f sign A (n+1) k s
  pure (earlier,spoof f verify (n+1) k r)

theorem lastView (f : K → K) (sign : K → M → ProbComp T) (verify : K → M → T → Bool)
    (A : Station K M T State) (n : ℕ) (k : K) :
    (joint f sign verify A n k).eval.map Prod.snd =
      (play f sign (target f sign verify A n) k).eval.map (spoof f verify (n+1) k) := by
  simp [joint,round,play,target,ProbComp.eval_bind,ProbComp.eval_pure,
    PMF.map_bind,PMF.map_comp,PMF.bind_bind,PMF.bind_map,Function.comp_def,ProbComp.eval_map]

theorem combine (μ : PMF (Bool × Bool)) :
    (μ.map (fun z => z.1 || z.2)) true ≤ (μ.map Prod.fst) true + (μ.map Prod.snd) true := by
  simp only [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  apply (μ.toOuterMeasure.mono (s₂ := _ ∪ _) ?_).trans (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _)
  rintro ⟨a,b⟩ h
  exact Bool.or_eq_true_iff.mp h

noncomputable def risk (f : K → K) (sign : K → M → ProbComp T) (verify : K → M → T → Bool)
    (A : Station K M T State) (seed : PMF K) (n index : ℕ) :=
  let keys := seed.map (f^[index])
  let B := target f sign verify A n
  (keys.bind fun k => mac f verify (n+1) sign B k) true +
    (keys.bind fun k => (substitute f sign B k).map (second f k)) true

noncomputable def total (f : K → K) (sign : K → M → ProbComp T) (verify : K → M → T → Bool)
    (A : Station K M T State) (seed : PMF K) : ℕ → ℕ → ENNReal
  | 0,_ => 0
  | n+1,i => total f sign verify A seed n (i+1) + risk f sign verify A seed n i

theorem stream (f : K → K) (sign : K → M → ProbComp T) (verify : K → M → T → Bool)
    (A : Station K M T State) (seed : PMF K) (n index : ℕ) :
    ((seed.map (f^[index])).bind fun k => (history f sign verify A n k).eval.map Prod.snd) true ≤
      total f sign verify A seed n index := by
  induction n generalizing index with
  | zero =>
    simp [history,total,ProbComp.eval_bind,PMF.map_bind,← PMF.bind_pure_comp,Function.comp_def,PMF.bind_const]
  | succ n ih =>
    let keys := seed.map (f^[index])
    let μ := keys.bind fun k => (joint f sign verify A n k).eval
    have earlier : μ.map Prod.fst =
        (seed.map (f^[index+1])).bind fun k => (history f sign verify A n k).eval.map Prod.snd := by
      simp [μ,keys,joint,ProbComp.eval_bind,PMF.map_bind,PMF.bind_map,← PMF.bind_pure_comp,
        Function.comp_def,PMF.bind_const,Function.iterate_succ_apply']
      simp only [Function.iterate_succ_apply,← Function.iterate_succ_apply' f index]
    have later : μ.map Prod.snd = keys.bind fun k =>
        (play f sign (target f sign verify A n) k).eval.map (spoof f verify (n+1) k) := by
      simp only [μ,PMF.map_bind,lastView]
    have anySlot : (keys.bind fun k => (history f sign verify A (n+1) k).eval.map Prod.snd) =
        μ.map (fun z => z.1 || z.2) := by
      simp [μ,history,joint,ProbComp.eval_bind,PMF.map_bind,PMF.map_comp,Function.comp_def]
    change (keys.bind _) true ≤ _
    rw [anySlot]
    apply (combine μ).trans
    rw [earlier,later]
    exact add_le_add (ih (index+1)) (TESLATimed.bound f verify (n+1) index seed sign (target f sign verify A n))

noncomputable def macTotal (f : K → K) (sign : K → M → ProbComp T) (verify : K → M → T → Bool)
    (A : Station K M T State) (seed : PMF K) : ℕ → ℕ → ENNReal
  | 0,_ => 0
  | n+1,i => macTotal f sign verify A seed n (i+1) +
      ((seed.map (f^[i])).bind fun k => mac f verify (n+1) sign (target f sign verify A n) k) true

/-- Authenticated genuine disclosures remove the key-substitution term. All
pre-disclosure adversarial message and packet choices remain adaptive. -/
theorem genuine (f : K → K) (sign : K → M → ProbComp T) (verify : K → M → T → Bool)
    (A : Station K M T State) (auth : ∀ j s k, (A.disclose j s k).eval.map Prod.fst = PMF.pure k)
    (seed : PMF K) (n index : ℕ) :
    ((seed.map (f^[index])).bind fun k => (history f sign verify A n k).eval.map Prod.snd) true ≤
      macTotal f sign verify A seed n index := by
  apply (stream f sign verify A seed n index).trans_eq
  induction n generalizing index with
  | zero => rfl
  | succ n ih =>
    have honest (k : K) : substitute f sign (target f sign verify A n) k = PMF.pure k := by
      simp [substitute,play,target,ProbComp.eval_bind,ProbComp.eval_map,PMF.map_bind,PMF.bind_bind,
        PMF.map_comp,Function.comp_def,auth,PMF.bind_const]
    simp [total,macTotal,risk,ih,honest,second,PMF.bind_const]

end Foundations.TESLAStream
