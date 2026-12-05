import Definitions.Def_Foundations_FOImageFilter
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UntilBad

/-! # The adaptive false-positive term of Boneh–Shoup Theorem 12.10
Only public hash queries assign fresh coins in the simulator. Its cache
can start with the challenge coins installed. Completing its missing
coordinates after each step controls all image tests, even repeated tests
that resolve to the same unqueried message. -/
namespace Foundations.FOFalsePositive
open Cslib Cslib.Probability
open scoped ENNReal
variable {M R C : Type} [Fintype M] [DecidableEq M] [Finite R] [DecidableEq C]
abbrev Cache (M R : Type) := M → Option R
abbrev Resp (R : Type) : M ⊕ C → Type := Sum.elim (fun _ => R) (fun _ => Bool)
def cost : M ⊕ C → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

variable (coins : PMF R) (E : M → R → C) (D : C → Option M) (challenge : C)

def check (k : Cache M R) (c : C) : Bool :=
  decide (c=challenge) || ((D c).bind fun m => (k m).map fun r => decide (E m r=c)).getD false

noncomputable def lazy : (q : M ⊕ C) → StateT (Cache M R) PMF (Resp R q)
  | .inl m => RandomOracle.answer (fun _ => coins) m
  | .inr c => fun k => PMF.pure (check E D challenge k c,k)

noncomputable def eager (T : M → R) : (q : M ⊕ C) → PMF (Resp R q)
  | .inl m => PMF.pure (T m)
  | .inr c => PMF.pure (check E D challenge (some ∘ T) c)

theorem step (ε : ℝ≥0∞) (spread : ∀ m c,coins.toOuterMeasure {r | E m r=c}≤ε)
    (q : M ⊕ C) (k : Cache M R) :
    CloseTo (((lazy coins E D challenge q k).bind fun x =>
      (RandomOracle.complete (fun _ : M => coins) x.2).map (x.1,·)))
      ((RandomOracle.complete (fun _ : M => coins) k).bind fun T =>
        (eager E D challenge T q).map (·,T)) (cost q*ε) := by
  cases q with
  | inl m =>
    simp only [cost,Sum.elim_inl,Nat.cast_zero,zero_mul,lazy,eager,PMF.pure_map]
    rw [show ((RandomOracle.answer (fun _ : M => coins) m k).bind fun x =>
      (RandomOracle.complete (fun _ : M => coins) x.2).map (x.1,·)) = _ from
      RandomOracle.answer_complete (fun _ : M => coins) k m]
    exact CloseTo.refl _
  | inr c =>
    simp only [cost,Sum.elim_inr,Nat.cast_one,one_mul,lazy,eager,PMF.pure_bind,PMF.pure_map]
    let μ := RandomOracle.complete (fun _ : M => coins) k
    change CloseTo (μ.map (check E D challenge k c,·))
      (μ.bind fun T => PMF.pure (check E D challenge (some ∘ T) c,T)) ε
    by_cases hc : c=challenge
    · simp [check,hc,PMF.map]; exact (CloseTo.refl _).mono zero_le
    cases hd : D c with
    | none => simp [check,hc,hd,PMF.map]; exact (CloseTo.refl _).mono zero_le
    | some m =>
      cases hk : k m with
      | some r =>
        refine (Interactive.CloseTo.bind_of_eq_on μ _ _ ∅ fun T ht _ => ?_).mono (by simp)
        have h := RandomOracle.complete_agrees (fun _ : M => coins) k T ht m r hk
        simp [check,hd,hk,h]
      | none =>
        refine (Interactive.CloseTo.bind_of_eq_on μ _ _ {T | E m (T m)=c} fun T _ ht => ?_).mono ?_
        · have hn : E m (T m)≠c := ht
          simp [check,hd,hk,hn,hc]
        · have ev : μ.map (fun T => T m)=coins := by
            simp [μ,RandomOracle.complete,PMF.pi_map_eval,hk]
          have hm := congrArg (fun v : PMF R => v.toOuterMeasure {r | E m r=c}) ev
          rw [PMF.toOuterMeasure_map_apply] at hm
          exact hm.trans_le (spread m c)

theorem adaptive {α : Type} (ε : ℝ≥0∞) (spread : ∀ m c,coins.toOuterMeasure {r | E m r=c}≤ε)
    (P : OracleComp (Resp (M:=M) (C:=C) R) α) (Q : ℕ) (bounded : P.IsCostBounded cost Q)
    (k : Cache M R) :
    CloseTo (((OracleComp.interpret (lazy coins E D challenge) P).run k).map Prod.fst)
      ((RandomOracle.complete (fun _ : M => coins) k).bind fun T =>
        OracleComp.interpret (eager E D challenge T) P) (Q*ε) :=
  OracleComp.closeTo_run_interpret_simulation_readOnly cost _ _ _ ε
    (step coins E D challenge ε spread) P bounded k

/-- The executable test only scans known public ciphertexts. The planted
challenge entry, if present, adds exactly the ciphertext already accepted
by the first comparison. This equality removes the trapdoor from the
simulated image port. -/
theorem public_test (correct : ∀ m r,D (E m r)=some m) (k : Cache M R)
    (known : List (M × R)) (covers : ∀ m r,k m=some r ↔ (m,r)∈known) (c : C) :
    check E D challenge k c =
      decide (c=challenge ∨ c∈known.map (fun mr => E mr.1 mr.2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,check,Bool.or_eq_true]
  constructor
  · rintro (hc|h)
    · exact Or.inl (by simpa using hc)
    · cases hd : D c with
      | none => simp [hd] at h
      | some m =>
        cases hk : k m with
        | none => simp [hd,hk] at h
        | some r =>
          have he : E m r=c := by simpa [hd,hk] using h
          exact Or.inr (List.mem_map.mpr ⟨(m,r),(covers m r).mp hk,he⟩)
  · rintro (hc|h)
    · exact Or.inl (by simpa using hc)
    · obtain ⟨⟨m,r⟩,hm,he⟩ := List.mem_map.mp h
      subst c
      exact Or.inr (by simp [correct,(covers m r).mpr hm])

end Foundations.FOFalsePositive
