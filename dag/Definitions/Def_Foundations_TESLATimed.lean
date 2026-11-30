import Definitions.Def_Foundations_TESLA
import Definitions.Def_Foundations_EnhancedDigestGame

/-! # Timed TESLA spoofing and key substitution

For a target slot the attacker sees the successor key, requests an honest
broadcast tag, and commits its packet before disclosure. The second phase may
substitute a disclosure after learning the genuine key. This separates the
one-query MAC game with successor-key leakage from finding a second preimage
given the genuine key. For injective chain functions the latter event is empty. -/
namespace Foundations.TESLATimed
open Cslib TESLA
variable {K M T State : Type}

structure Adversary (K M T State : Type) where
  choose : K → ProbComp (M × State)
  replace : State → T → ProbComp (Pending M T × State)
  disclose : State → K → ProbComp K

structure Record (K M T : Type) where
  honest : M
  packet : Pending M T
  claimed : K

abbrev Tags (M T : Type) := fun _ : M => T

noncomputable def before (A : Adversary K M T State) (successor : K) :
    ProbOracleComp (Tags M T) (M × Pending M T × State) := do
  let (m,s) ← ProbOracleComp.sample (A.choose successor)
  let t ← ProbOracleComp.query (spec := Tags M T) m
  let (p,s') ← ProbOracleComp.sample (A.replace s t)
  pure (m,p,s')

noncomputable def signing (sign : K → M → ProbComp T) (k : K) (m : M) (u : Unit) :=
  (sign k m).eval.map fun t => (t,u)

noncomputable def play (f : K → K) (sign : K → M → ProbComp T)
    (A : Adversary K M T State) (k : K) : ProbComp (Record K M T) := do
  let (m,s) ← A.choose (f k)
  let t ← sign k m
  let (p,s') ← A.replace s t
  let claimed ← A.disclose s' k
  pure ⟨m,p,claimed⟩

noncomputable def tagWin (verify : K → M → T → Bool) (slot : ℕ) (k : K)
    (m : M) (p : Pending M T) : Bool := by
  classical exact decide (p.slot = slot ∧ p.message ≠ m) && verify k p.message p.tag

noncomputable def spoof (f : K → K) (verify : K → M → T → Bool) (slot : ℕ)
    (k : K) (r : Record K M T) : Bool := by
  classical exact decide (receive slot r.packet = some r.packet ∧ r.packet.message ≠ r.honest ∧
    authenticate f verify (f k) 1 (slot+1) r.packet r.claimed)

noncomputable def second (f : K → K) (k claimed : K) : Bool := by
  classical exact decide (claimed ≠ k ∧ f claimed = f k)

/-- The second-preimage attacker receives the sampling challenge key. It
can therefore generate both phases locally and output the proposed disclosure. -/
noncomputable def substitute (f : K → K) (sign : K → M → ProbComp T)
    (A : Adversary K M T State) (k : K) := (play f sign A k).eval.map Record.claimed

noncomputable def mac (f : K → K) (verify : K → M → T → Bool) (slot : ℕ)
    (sign : K → M → ProbComp T) (A : Adversary K M T State) (k : K) :=
  (ProbOracleComp.runWith (signing sign k) (before A (f k)) ()).map
    fun z => tagWin verify slot k z.1.1 z.1.2.1

theorem marginal (f : K → K) (verify : K → M → T → Bool) (slot : ℕ)
    (sign : K → M → ProbComp T) (A : Adversary K M T State) (k : K) :
    ((play f sign A k).eval.map (fun r => tagWin verify slot k r.honest r.packet)) =
      mac f verify slot sign A k := by
  simp [mac,before,play,signing,ProbComp.eval_bind,ProbComp.eval_pure,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,ProbOracleComp.runWith_sample,
    PMF.map_bind,PMF.pure_map,PMF.bind_map,PMF.map_comp,Function.comp_def,Prod.map_def]

  simp only [← PMF.bind_pure_comp,Function.comp_def,PMF.bind_const]

theorem split (f : K → K) (verify : K → M → T → Bool) (slot : ℕ)
    (k : K) (r : Record K M T) (h : spoof f verify slot k r = true) :
    tagWin verify slot k r.honest r.packet = true ∨ second f k r.claimed = true := by
  classical
  simp only [spoof,decide_eq_true_eq] at h
  obtain ⟨hr,hn,_,_,he,hv⟩ := h
  have hs : r.packet.slot=slot := by by_contra hh; simp [receive,hh] at hr
  by_cases eq : r.claimed=k
  · left; simpa [tagWin,hs,hn,eq] using (eq ▸ hv : verify k r.packet.message r.packet.tag = true)
  · right; simpa [second,eq] using he

theorem bound (f : K → K) (verify : K → M → T → Bool) (slot index : ℕ)
    (seed : PMF K) (sign : K → M → ProbComp T) (A : Adversary K M T State) :
    let keys := seed.map (f^[index])
    ((keys.bind fun k => (play f sign A k).eval.map (spoof f verify slot k)) true) ≤
      (keys.bind fun k => mac f verify slot sign A k) true +
      (keys.bind fun k => (substitute f sign A k).map (second f k)) true := by
  classical
  dsimp only
  let keys := seed.map (f^[index])
  have each (k : K) :
      ((play f sign A k).eval.map (spoof f verify slot k)) true ≤ (mac f verify slot sign A k) true +
        ((substitute f sign A k).map (second f k)) true := by
    rw [← marginal]
    simp only [substitute,PMF.map_comp,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    let μ := (play f sign A k).eval
    apply (μ.toOuterMeasure.mono (s₂ := _ ∪ _) ?_).trans (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _)
    intro r hr
    exact split f verify slot k r hr
  simp only [PMF.bind_apply]
  rw [← tsum_add]
  exact tsum_le_tsum fun k => (mul_le_mul_of_nonneg_left (each k) zero_le).trans_eq (mul_add ..)

end Foundations.TESLATimed
