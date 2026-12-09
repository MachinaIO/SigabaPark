import Definitions.Def_Foundations_RSAFDHMachineGame

/-! # The signing-query loss for ordinary interval RSA-FDH in the ROM
Public hash queries are discharged inside the clocked client. Only its admitted
signature calls count toward the query factor in the ideal and finite replay games. -/
namespace Foundations.RSAFDHIntervalBudget
open SigabaNeo Cslib ROM RSAFDHMachineGame FDHMachineStrategy RevealInversion
open RSAFDHWordDriver RSARevealBounded RSARevealExperiment
variable {n : ℕ} [NeZero n]
theorem budget {I X Y : Type} [DecidableEq I] (c : Codec I X Y) (A : Machine 2) (input coins : Word)
    (ys : I → Y) (v : I → X) (j : I) (x : X) (l : Transcript I X)
    (Q : ℕ) (hq : (client c ys A input coins).IsQueryBounded Q)
    (hr : RevealInversion.run (strategy c A input coins) ys (fun i => some (v i)) (A.time+1) []=some ((j,x),l)) :
    (l.map Prod.fst).toFinset.card≤Q := by
  have hb := bound c ys A input coins
  have eq := follows v ys (strategy c A input coins) (client c ys A input coins) A.time hb []
    (by intro m;simp [strategy])
  rw [hr] at eq
  have e := congrArg (fun z : (I × X) × Transcript I X => z.2.length) (Option.some.inj eq)
  have len := traceLen v _ _ hq []
  exact (List.toFinset_card_le _).trans (by simp at e len ⊢;omega)


theorem ideal (m w L p q e Q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : 2^w<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e))
    (other : Word → Word) (A : Machine 2) (input coins : Word)
    (queries : ∀ hash, (client (plain (n:=n) m w L other) hash A input coins).IsQueryBounded Q) :
    let S := strategy (plain (n:=n) m w L other) A input coins
    (∑ hash, if (forge w e hb perm S (A.time+1) hash).isSome then (1:ℝ) else 0) /
      Fintype.card (Msg m → BitString w) ≤
    2.72*(Q+1)*((∑ y : ZMod n, single Q e (driver w hb S) (A.time+1) (RSARevealRange.interval (2^w) hb) y)/n) := by
  classical
  intro S
  let E := RSAFDHRangeROM.table (I:=Msg m) w e hb perm
  have bound := RSARevealSampling.all_challenges p q e Q hp hq hne hn he hepos (driver w hb S) (A.time+1) (RSARevealRange.interval (2^w) hb) (show (0:ZMod n)∉_ by intro h;simpa using ((RSARevealRange.membership _ hb _).mp h).1)
  rw [← E.sum_comp (fun hash => if (forge w e hb perm S (A.time+1) hash).isSome then (1:ℝ) else 0),
    ← Fintype.card_congr E]
  simp only [E,forge_law]
  apply bound
  intro xs i x l hr
  rw [driver_run] at hr
  exact budget _ A input coins _ _ i x l Q (queries _) hr


theorem inversion {n : ℕ} [NeZero n] (m w L p q e T Q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : 2^w<n) (width : n≤4*2^w)
    (perm : Function.Bijective (fun x : ZMod n => x^e))
    (other : Word → Word) (A : Machine 2) (input coins : Word)
    (queries : ∀ hash, (client (plain (n:=n) m w L other) hash A input coins).IsQueryBounded Q) :
    let S := strategy (plain (n:=n) m w L other) A input coins
    (∑ hash, if (forge w e hb perm S (A.time+1) hash).isSome then (1:ℝ) else 0) /
      Fintype.card (Msg m → BitString w) ≤
    2.72*(Q+1)*((∑ y : ZMod n, finiteSingle Q e (2^w) T hb (driver w hb S) (A.time+1) y)/n +
      Fintype.card (Msg m)*(3/4:ℝ)^T) := by
  classical
  intro S
  let E := RSAFDHRangeROM.table (I:=Msg m) w e hb perm
  have bound := security p q e Q (2^w) T hp hq hne hn he hepos hb width (driver w hb S) (A.time+1)
  rw [← E.sum_comp (fun hash => if (forge w e hb perm S (A.time+1) hash).isSome then (1:ℝ) else 0),
    ← Fintype.card_congr E]
  simp only [E,forge_law]
  apply bound
  intro xs i x l hr
  rw [driver_run] at hr
  exact budget _ A input coins _ _ i x l Q (queries _) hr


end Foundations.RSAFDHIntervalBudget
