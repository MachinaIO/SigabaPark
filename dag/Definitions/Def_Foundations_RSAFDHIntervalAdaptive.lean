import Definitions.Def_Foundations_RSAFDHIntervalDomination

/-! # Adaptive timeout bound for a memoized interval blinder
An adaptive client pays for its number of calls, independently of the size
of the message space.  The real handler decodes the compiled retry machine
on each fresh address. Repeated queries replay the stored option. -/
namespace Foundations.RSAFDHIntervalAdaptive
open SigabaNeo Cslib ROM NumberKit RSATDF RSARevealRange RSARevealFairTape RSAFDHIntervalDomination

private theorem same {X : Type} (D : PMF X) (δ : ℝ) : Dominated D D 1 δ := by
  refine ⟨0,?_,?_⟩ <;> simp

theorem interpret {K X S : Type} {spec : OracleSpec K} (δ : ℝ) (pos : 0≤δ)
    (cost : K → ℕ) (F G : (k : K) → StateT S PMF (spec k))
    (step : ∀ k s, Dominated (F k s) (G k s) 1 (cost k*δ))
    {C : OracleComp spec X} {N : ℕ} (clock : C.IsCostBounded cost N) (s : S) :
    Dominated ((OracleComp.interpret F C).run s) ((OracleComp.interpret G C).run s) 1 (N*δ) := by
  induction clock generalizing s with
  | pure x n =>
    rw [OracleComp.run_interpret_pure,OracleComp.run_interpret_pure]
    exact same _ _
  | liftBind k c n _ ih =>
    simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      Probability.PMF.monad_bind_eq_bind,Nat.cast_add,add_mul]
    rw [add_comm ((n:ℝ)*δ)]
    exact dominated_bind (by positivity) (by positivity) (step k s) (fun x _ => ih x.1 x.2)

theorem memo {K V : Type} [DecidableEq K] (F G : K → PMF V) (δ : ℝ)
    (step : ∀ k,Dominated (F k) (G k) 1 δ) (k : K) (s : List (K × V)) :
    Dominated (memoize F k s) (memoize G k s) 1 δ := by
  cases h : s.lookup k with
  | some v => simp only [memoize,h];exact same _ _
  | none => simp only [memoize,h];exact dominated_map (step k) _

theorem adaptive {K X : Type} [DecidableEq K] {n : ℕ} [NeZero n] (l e T N : ℕ)
    (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l)) (hb : bound l<n) (hi : n≤4*bound l)
    (u : K → (ZMod n)ˣ) (perm : ∀ k,Function.Bijective (image e (u k)))
    (C : OracleComp (fun _ : K => Option ℕ) X) (clock : C.IsCostBounded (fun _ => 1) N)
    (s : List (K × Option ℕ)) :
    let F := fun k => (Probability.PMF.uniformOfFinset (accepted e (bound l) hb (u k))
      (existsBlinder l e hb (u k) (perm k))).map some
    let G := fun k => ((RSARevealRetryMachine.machine (2*l) e (bound l) T).run
      (RSABlinderTrial.input (2*l) n (u k:ZMod n).val)).map RSARevealRetryMachine.decode
    Dominated ((OracleComp.interpret (memoize F) C).run s) ((OracleComp.interpret (memoize G) C).run s)
      1 (N*(3/4:ℝ)^T) := by
  intro F G
  apply interpret _ (by positivity) _ _ _ _ clock s
  intro k tab
  simp only [Nat.cast_one,one_mul]
  exact memo F G _ (fun j => physical l e T hl hn hw hb hi (u j) (perm j)) k tab
end Foundations.RSAFDHIntervalAdaptive
