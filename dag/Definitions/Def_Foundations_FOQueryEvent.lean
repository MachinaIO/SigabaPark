import Definitions.Def_Foundations_FOImageMachineLaw
/-! # The FO query event for Game 0 and the public-image simulator
Instrumentation retains the attacker's private coins and its replies and
adds one flag recording a public query of the hidden message. It preserves
the image-query budget even on branches with repeated private lookups. -/
namespace Foundations.FOQueryEvent
open SigabaNeo Cslib Probability ROM FOFalsePositive FOImageMachineLaw
open scoped ENNReal
abbrev Port := Fin 2 × Word
abbrev Spec := OracleSpec.sum (fun n : ℕ => Fin (n+1)) (fun _ : Port => Word)
def hit (target : Word) : ℕ ⊕ Port → Bool
  | .inl _ => false
  | .inr q => decide (q.1≠0 ∧ q.2=target)
def record (target : Word) (q : ℕ ⊕ Port) (seen : Bool) : OracleComp Spec (Spec q × Bool) :=
  (fun x => (x,seen || hit target q)) <$> OracleComp.query q

def observe {α : Type} (target : Word) (P : OracleComp Spec α) :=
  (OracleComp.interpret (m:=StateT Bool (OracleComp Spec)) (record target) P).run false

theorem budget {α : Type} (x : Word) (P : OracleComp Spec α) (Q : ℕ)
    (h : P.IsCostBounded (Sum.elim (fun _ => 0) price) Q) :
    (observe x P).IsCostBounded (Sum.elim (fun _ => 0) price) Q := by
  apply OracleComp.IsCostBounded.run_interpret _ h false
  intro q s
  change OracleComp.IsCostBounded _ ((fun v => (v,s || hit x q)) <$> OracleComp.query q) _
  rw [←bind_pure_comp]
  simpa using OracleComp.IsCostBounded.liftBind (cost:=Sum.elim (fun _ => 0) price)
    q (fun v => pure (v,s || hit x q)) 0 (fun _ => .pure _ 0)

theorem event {M R : Type} [Fintype M] [DecidableEq M] [Finite R]
    (coins : PMF R) (E : M → R → Word) (D : Word → Option M) (challenge : Word)
    (parse : Word → Option M) (encode : R → Word) (ε : ℝ≥0∞)
    (spread : ∀ m c,coins.toOuterMeasure {r | E m r=c}≤ε)
    (A : Machine 2) (input target : Word) (Q : ℕ)
    (h : (A.machine.runOracle A.time input).IsCostBounded (Sum.elim (fun _ => 0) price) Q)
    (k : Cache M R) :
    let P := observe target (A.machine.runOracle A.time input)
    let known := (ProbOracleComp.runWith (sim coins E D challenge parse encode) P k).map
      (fun z => z.1.2)
    let full := ((RandomOracle.complete (fun _ : M => coins) k).bind fun T =>
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (real E D challenge parse encode T)) P).map Prod.snd
    CloseTo full known (Q*ε) := by
  intro P known full
  have hh := (program coins E D challenge parse encode ε spread P Q (budget target _ Q h) k).symm.map Prod.snd
  simpa only [known,full,PMF.map_comp,Function.comp_def] using hh
end Foundations.FOQueryEvent
