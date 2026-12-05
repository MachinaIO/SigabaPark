import Definitions.Def_Foundations_ThresholdOracleClock

/-! # Adaptive threshold adversary driver

The initial channel hands the base public view to the simulator. The adversary
runs on its original threshold parameters. A final handler receives every bit of
the adversary output, including the output at timeout.
-/
namespace Foundations.ThresholdOracleDriver
open SigabaNeo Cslib
abbrev Word := List Bool
variable {ops : ℕ} {σ : Type}

noncomputable def core (A : Machine ops) (pw : Word) (answerCap : ℕ) :=
  OutQ.outQuery (ThresholdOracleClock.machine (A.fixInput pw)) answerCap

noncomputable def driver (A : Machine ops) (pw : Word) (viewCap answerCap : ℕ) :=
  InSubmit.submit (core A pw answerCap) viewCap

noncomputable def oracle (init : Word → σ → PMF σ) (step : Fin ops × Word → StateT σ PMF Word)
    (finish : Word → StateT σ PMF Word) : Fin (ops+2) × Word → StateT σ PMF Word :=
  fun (o,w) => Fin.lastCases (fun s => (init w s).map (fun t => ([],t)))
    (fun i => Fin.lastCases (finish w) (fun j => step (j,w)) i) o

theorem law (A : Machine ops) (pw : Word) (viewCap answerCap : ℕ)
    (init : Word → σ → PMF σ) (step : Fin ops × Word → StateT σ PMF Word) (finish : Word → StateT σ PMF Word)
    (bounded : ∀ w s, ∀ a ∈ (finish w s).support, a.1.length ≤ answerCap)
    (x : Word) (hx : x.length ≤ viewCap) (s : σ) :
    (driver A pw viewCap answerCap).runWith (oracle init step finish) x s =
    (init x s).bind (fun z => (A.runWith step pw z).bind (fun r => finish r.1 r.2)) := by
  let O := oracle init step finish
  let J := fun q : Fin (ops+1) × Word => O (q.1.castSucc,q.2)
  have last (w : Word) : J (Fin.last ops,w) = finish w := by simp [J,O,oracle]
  have inner : (fun q : Fin ops × Word => J (q.1.castSucc,q.2)) = step := by
    funext q; simp [J,O,oracle]
  have hb : ∀ w z, ∀ a ∈ (J (Fin.last ops,w) z).support, a.1.length ≤ answerCap := by
    intro w z;rw [last];exact bounded w z
  have halt (z : σ) : OutQ.Halts (core A pw answerCap) J x z :=
    OutQ.halts_outQuery _ _ _ _ _ (ThresholdOracleClock.halts _ _ _ _) hb
  rw [driver, InSubmit.runWith_submit_le _ _ O x hx s (fun r _ => halt r.2)]
  rw [show O (Fin.last (ops+1),x) s = (init x s).map (fun t => (([] : Word),t)) by simp [O,oracle]]
  rw [PMF.bind_map]
  apply congrArg
  funext z
  change (core A pw answerCap).runWith J x z = _
  rw [core,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts _ _ _ _) hb,inner,
    ThresholdOracleClock.law,Machine.runWith_fixInput]
  simp only [last]

theorem cost (A : Machine ops) (pw : Word) (V N : ℕ) :
    (driver A pw V N).cost ≤ (2*V+39)*(N+29)*(2*(A.time+2)^2)*fixFactor pw.length*A.cost := by
  have h := InSubmit.cost_submit_le (core A pw N) V
  have o := OutQ.cost_outQuery_le (ThresholdOracleClock.machine (A.fixInput pw)) N
  have c := ThresholdOracleClock.cost (A.fixInput pw)
  have f := A.cost_fixInput_le pw
  simp only [Machine.time_fixInput] at c
  calc
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ o
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ f))
    _ = _ := by unfold InSubmit.subFactor;ring

/-- A single polynomial applies to both drivers, independently of the primitive and channel count. -/
theorem cost_uniform (A : Machine ops) (pw : Word) (V N : ℕ) :
    (driver A pw V N).cost ≤ 4 * (V + N + pw.length + A.cost + 39)^7 := by
  let z := V + N + pw.length + A.cost + 39
  have ht : A.time ≤ A.cost := by unfold Machine.cost; omega
  have hf : fixFactor pw.length ≤ (pw.length+2)*(pw.length+3) := by
    unfold fixFactor
    have : Nat.size (pw.length+2) ≤ pw.length+2 := Nat.size_le.mpr Nat.lt_two_pow_self
    exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 2*V+39 ≤ 2*z := by dsimp [z];omega
  have h2 : N+29 ≤ z := by dsimp [z];omega
  have h3 : A.time+2 ≤ z := by dsimp [z];omega
  have h4 : fixFactor pw.length ≤ z*z := hf.trans (Nat.mul_le_mul (by dsimp [z];omega) (by dsimp [z];omega))
  have h5 : A.cost ≤ z := by dsimp [z];omega
  calc
    _ ≤ _ := cost A pw V N
    _ ≤ (2*z)*z*(2*z^2)*(z*z)*z := by gcongr
    _ = _ := by ring

end Foundations.ThresholdOracleDriver
