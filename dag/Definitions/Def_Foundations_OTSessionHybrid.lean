import Definitions.Def_Foundations_OTSessionLoop

/-! Computational sequential composition on a serialized adaptive party state.
Every one-session test contains the actual remaining real sessions followed
by the original adversary. The suffix re-enters one copy of the session
machine and has polynomial cost uniformly in the number of sessions. -/
namespace Foundations.OTSessionLoop
open SigabaNeo Cslib AdaptiveOTSessions MerkleBounds

noncomputable def tailTest (M A : Machine) (B t : ℕ) := (repeats M B t).andThenLin A

theorem tail_uniform : ∃ K e : ℕ,∀ (M A : Machine) B t,
    (tailTest M A B t).cost ≤ K*(M.cost+A.cost+B+t+1)^e := by
  let z := fun i : Machine × Machine × ℕ × ℕ => i.1.cost+i.2.1.cost+i.2.2.1+i.2.2.2
  have hm : Poly z (fun i => i.1.cost) := linear fun i => by dsimp [z];omega
  have ha : Poly z (fun i => i.2.1.cost) := linear fun i => by dsimp [z];omega
  have hb : Poly z (fun i => i.2.2.1) := linear fun i => by dsimp [z];omega
  have ht : Poly z (fun i => i.2.2.2) := linear fun i => by dsimp [z];omega
  have hp : Poly z (fun i => (tailTest i.1 i.2.1 i.2.2.1 i.2.2.2).cost) :=
    (((const 500000).mul (repeat_poly hb ht hm)).mul ha).of_le fun i => Machine.cost_andThenLin_le_mul ..
  obtain ⟨K,e,h⟩ := hp
  exact ⟨K,e,fun M A B t => h (M,A,B,t)⟩

theorem tail_test (M A : Machine) (B t : ℕ) (μ : PMF Word)
    (hM : ∀ a : Word,a.length≤B → ∀ w∈(M.run a).support,w.length≤B) (hμ : ∀ x∈μ.support,x.length≤B) :
    (tailTest M A B t).acceptProb μ = A.acceptProb (μ.bind (sessions M.run t)) := by
  unfold Machine.acceptProb
  rw [PMF.bind_bind]
  congr 2
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  rw [tailTest,Machine.run_andThenLin,run_repeats _ _ _ hM _ (hμ x hx)]

theorem computational : ∃ K e : ℕ,∀ (s : ℕ) (M A : Machine) (B T : ℕ)
    (ideal : Word → PMF Word), (∀ a : Word,a.length≤B → ∀ w∈(M.run a).support,w.length≤B) →
    (∀ x, x.length≤B → ∀ y∈(ideal x).support,y.length≤B) →
    (∀ x, x.length≤B → ∀ D : Machine,IndistBits s D.cost (D.acceptProb (M.run x)) (D.acceptProb (ideal x))) →
    ∀ x, x.length≤B →
    |A.acceptProb (sessions M.run T x)-A.acceptProb (sessions ideal T x)| ≤
      T*Real.sqrt ((K*(M.cost+A.cost+B+T+1)^e : ℕ)/(2:ℝ)^s) := by
  obtain ⟨K,e,hcost⟩ := tail_uniform
  refine ⟨K,e,?_⟩
  intro s M A B T ideal hM hI single
  let δ := Real.sqrt ((K*(M.cost+A.cost+B+T+1)^e : ℕ)/(2:ℝ)^s)
  suffices ∀ t≤T,∀ x : Word,x.length≤B →
      |A.acceptProb (sessions M.run t x)-A.acceptProb (sessions ideal t x)|≤t*δ by exact this T le_rfl
  intro t
  induction t with
  | zero => simp [sessions]
  | succ t ih =>
    intro ht x hx
    have one := single x hx (tailTest M A B t)
    have cm (w) (hw : w∈(M.run x).support) := hM x hx w hw
    rw [tail_test _ _ _ _ _ hM cm,tail_test _ _ _ _ _ hM (hI x hx)] at one
    have hop : |A.acceptProb ((M.run x).bind (sessions M.run t))-
        A.acceptProb ((ideal x).bind (sessions M.run t))|≤δ := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,le_div_iff₀ (by positivity),mul_comm]
      apply one.trans
      exact_mod_cast ((hcost M A B t).trans (by gcongr <;> omega) :
        (tailTest M A B t).cost ≤ K*(M.cost+A.cost+B+T+1)^e)
    have rest : |A.acceptProb ((ideal x).bind (sessions M.run t)) -
        A.acceptProb ((ideal x).bind (sessions ideal t))| ≤ t*δ := by
      unfold Machine.acceptProb
      simp only [PMF.bind_bind,←PMF.toOuterMeasure_apply_singleton]
      apply CSKit.abs_outer_bind_sub_le
      intro w hw
      simpa only [Machine.acceptProb,PMF.toOuterMeasure_apply_singleton] using ih (by omega) w (hI x hx w hw)
    change |_ - A.acceptProb ((ideal x).bind (sessions ideal t))| ≤ _
    apply (abs_sub_le _ (A.acceptProb ((ideal x).bind (sessions M.run t))) _).trans
    simpa only [sessions,Nat.cast_succ,add_mul,one_mul,add_comm] using add_le_add hop rest

end Foundations.OTSessionLoop
