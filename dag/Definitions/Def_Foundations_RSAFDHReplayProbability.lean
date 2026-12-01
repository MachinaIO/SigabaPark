import Definitions.Def_Foundations_RSAFDHGeneratedForgery

/-! # Explicit inversion loss of the RSA-FDH replay kernel
For each outside table, generated key and coin tape in the actual ROM
decomposition, the true-output probability of its independent FDH table
is bounded by the finite RSA inversion probability plus sampling failure. -/
namespace Foundations.RSAFDHReplayProbability
open Classical SigabaNeo Cslib ROM RSAFDHMachineGame RSAFDHWordDriver FDHMachineStrategy
open RSARevealBounded RSARevealExperiment

set_option maxHeartbeats 1200000 in
theorem bound {n : ℕ} [NeZero n] (m w L p q e T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (epos : 0<e) (hb : 2^w<n) (width : n≤4*2^w)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (other : Word → Word)
    (A : Machine 2) (input coins : Word) :
    let S := strategy (plain (n:=n) m w L other) A input coins
    prob ((Probability.PMF.pi (fun _ : Msg m => Probability.PMF.uniformOfFintype (BitString w))).map
      (fun ys => (forge w e hb perm S (A.time+1) ys).isSome)) (·=true) ≤
      2.72*(A.time+1)*((∑ y : ZMod n, finiteSingle A.time e (2^w) T hb (driver w hb S) (A.time+1) y)/n +
        Fintype.card (Msg m)*(3/4:ℝ)^T) := by
  intro S
  rw [prob,PMF.toOuterMeasure_map_apply,Probability.PMF.pi_uniformOfFintype,
    Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have size (F : (Msg m → BitString w) → Bool) :
      (((Finset.univ.filter (fun x => F x=true)).card : ℕ) : ℝ)=∑ x,if F x then (1:ℝ) else 0 := by
    simp [←Finset.sum_filter]
  let F := fun ys : Msg m → BitString w => (forge w e hb perm S (A.time+1) ys).isSome
  have eq : (Finset.univ.filter (fun x => x∈F ⁻¹' {a | a=true}))=Finset.univ.filter (fun x => F x=true) := by
    ext x;simp
  rw [eq]
  change (((Finset.univ.filter (fun x => F x=true)).card : ℕ) : ℝ) / Fintype.card (Msg m → BitString w) ≤ _
  exact (congrArg (fun z : ℝ => z / Fintype.card (Msg m → BitString w)) (size F)).le.trans
    (inversion m w L p q e T hp hq hne hn he epos hb width perm other A input coins)
end Foundations.RSAFDHReplayProbability
