import Definitions.Def_Foundations_SessionHybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
/-! Boneh–Shoup Theorem 18.4. The induction charges only verification queries. A failed guess preserves the current token. Before subtracting one verification from the budget we bound success by its unconditional hit probability plus continuation success. Listening consumes a fresh independent block. Randomized internal state and arbitrary interleaving of channels are allowed. -/
namespace Foundations.SessionGuess
open SigabaNeo Cslib StreamSessions
abbrev P := ProbOracleComp (fun _ : Fin 2 × Word => Word) Word
def charge (q : Fin 2 × Word) : ℕ := if q.1=0 then 0 else 1
abbrev Budget (p : P) := OracleComp.IsCostBounded (Sum.elim (fun _ => 0) charge) p
noncomputable def draws (m : ℕ) : ℕ → PMF (List Word)
  | 0 => PMF.pure []
  | n+1 => (uniformWord m).bind fun x => (draws m n).map (x::·)
noncomputable def event (p : P) (st : State) :=
  (ProbOracleComp.runWith oracle p st).map (fun z => z.2.isNone)
noncomputable def ideal (m n : ℕ) (p : P) :=
  (draws m n).bind fun xs => event p (some xs)

theorem avg {α β : Type} (μ : PMF α) (f : α → PMF β) (y : β) (d : ENNReal)
    (h : ∀ x,f x y ≤ d) : (μ.bind f) y ≤ d := by
  rw [PMF.bind_apply]
  calc _ ≤ ∑' x, μ x*d := tsum_le_tsum fun x => mul_le_mul_right (h x) _
       _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem query (q : Fin 2 × Word) (k : Word → P) (st : State) :
    event (ProbOracleComp.query q >>= k) st = event (k (step q.1 q.2 st).1) (step q.1 q.2 st).2 := by
  simp [event,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle]

theorem ideal_bound (p : P) (b : ℕ) (budget : Budget p b) (m n : ℕ) :
    ideal m n p true ≤ (b : ENNReal) * (1/2^m) := by
  induction p generalizing b n with
  | pure a =>
    simp [ideal,event,ProbOracleComp.runWith_pure,PMF.bind_const,PMF.pure_apply]
  | liftBind q k ih =>
    obtain ⟨fits,rest⟩ := OracleComp.IsCostBounded.liftBind_iff.mp budget
    cases q with
    | inl j =>
      have e (st : State) : event (.liftBind (.inl j) k) st =
          (ProbComp.unifOracle j).bind fun y => event (k y) st := by
        change event (OracleComp.query (Sum.inl j) >>= k) st=_
        rw [←ProbOracleComp.sample_unifFin]
        simp [event,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ProbComp.unifFin,ProbComp.eval]
      simp only [ideal,e]
      rw [PMF.bind_comm]
      apply avg
      intro y
      exact ih y b (by simpa using rest y) n
    | inr q =>
      have run (st : State) : event (.liftBind (.inr q) k) st =
          event (k (step q.1 q.2 st).1) (step q.1 q.2 st).2 := query q k st
      cases n with
      | zero =>
        simp only [ideal,draws,PMF.pure_bind,run,step]
        have h := ih [] (b-charge q) (rest _) 0
        simp only [ideal,draws,PMF.pure_bind] at h
        exact h.trans (mul_le_mul_left (by exact_mod_cast Nat.sub_le b (charge q) : ((b-charge q:ℕ):ENNReal)≤b) _)
      | succ n =>
        by_cases listen : q.1=0
        · simp only [ideal,draws,PMF.bind_bind,PMF.bind_map]
          apply avg
          intro x
          simp only [Function.comp_apply,run,step,if_pos listen]
          simpa only [ideal,Function.comp_def] using ih x b (by simpa [charge,listen] using rest x) n
        · let D := draws m n
          let μ := uniformWord m
          let F (x : Word) := D.bind fun xs => event (k [false]) (some (x::xs))
          let G (x : Word) := D.bind fun xs => event (.liftBind (.inr q) k) (some (x::xs))
          have point (x : Word) : G x true ≤ (if x=q.2 then 1 else 0) + F x true := by
            by_cases eq : x=q.2
            · exact (PMF.coe_le_one ..).trans (by simp [eq])
            · simp only [G,F,run,step,if_neg listen,if_neg (Ne.symm eq),if_neg eq,zero_add,le_refl]
          have prev := ih [false] (b-1) (by simpa [charge,listen] using rest [false]) (n+1)
          change ideal m (n+1) (k [false]) true ≤ _ at prev
          have eqF : ideal m (n+1) (k [false]) = μ.bind F := by simp [ideal,draws,μ,F,D,PMF.bind_bind,PMF.bind_map,Function.comp_def]
          rw [eqF] at prev
          have eqG : ideal m (n+1) (.liftBind (.inr q) k) = μ.bind G := by simp [ideal,draws,μ,G,D,PMF.bind_bind,PMF.bind_map,Function.comp_def]
          rw [eqG,PMF.bind_apply]
          have bpos : 1≤b := by simpa [charge,listen] using fits
          calc _ ≤ ∑' x, μ x*((if x=q.2 then 1 else 0) + F x true) := tsum_le_tsum fun x => mul_le_mul_right (point x) _
               _ = μ q.2 + (μ.bind F) true := by
                 simp only [mul_add,ENNReal.tsum_add,PMF.bind_apply]
                 congr 1
                 rw [tsum_eq_single q.2]
                 · simp
                 · intro y ne;simp [ne]
               _ ≤ (1/2^m) + (b-1:ℕ)*(1/2^m) := add_le_add (BitString.uniformList_apply_le m _) prev
               _ = _ := by rw [←one_add_mul];congr 1;exact_mod_cast (by omega : 1+(b-1)=b)

theorem draws_blocks (m n : ℕ) :
    (uniformWord (n*m)).map (SessionHybrid.blocks m n) = draws m n := by
  induction n with
  | zero => simp [draws,SessionHybrid.blocks,PMF.map_const]
  | succ n ih =>
    rw [show (n+1)*m=m+n*m by ring,show uniformWord (m+n*m)=_ from BitString.uniformList_add m (n*m),PMF.map_bind,draws]
    apply Probability.PMF.bind_congr_on_support
    intro x hx
    have sz := BitString.length_of_mem_support_uniformList hx
    rw [←ih,PMF.map_comp,PMF.map_comp]
    apply congrArg (fun f => (uniformWord (n*m)).map f)
    funext y
    simp [Function.comp_def,SessionHybrid.blocks,←sz]
noncomputable def wins (A : Machine 2) (pub : Word) (m n : ℕ) (μ : PMF Word) :=
  ((μ.bind fun x => (A.runWith oracle pub (some (SessionHybrid.blocks m n x))).map (fun z => z.2.isNone)) true).toReal

theorem machine_ideal (A : Machine 2) (pub : Word) (m n b : ℕ)
    (budget : Budget (A.machine.runOracle A.time pub) b) :
    wins A pub m n (uniformWord (n*m)) ≤ (b:ℝ)/2^m := by
  have h := ideal_bound _ b budget m n
  rw [ideal,←draws_blocks,PMF.bind_map] at h
  have z := ENNReal.toReal_mono (by finiteness) h
  simpa [wins,event,Machine.runWith,Function.comp_def,div_eq_mul_inv] using z

theorem time_budget (A : Machine 2) (pub : Word) : Budget (A.machine.runOracle A.time pub) A.time := by
  apply (A.machine.query_bounds_runOracle A.time pub).1.of_le
  intro q
  cases q with
  | inl _ => exact le_rfl
  | inr q => change charge q ≤ 1;unfold charge;split <;> omega
end Foundations.SessionGuess
