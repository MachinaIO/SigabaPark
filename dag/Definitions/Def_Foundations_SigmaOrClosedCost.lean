import Definitions.Def_Foundations_SigmaOrProverCost
import Definitions.Def_Foundations_SigmaOrFork

/-! A common budget for all OR stages. Each stage may have different
component machines and local packet widths. -/
namespace Foundations.SigmaOrClosedCost
open SigabaNeo Cslib SigmaShares SigmaORView SigmaSharesCost ShamirRoot MerkleBounds

structure Stages where
  prover : Inputs
  response : Inputs
  verifier : Inputs
  extractor : Inputs
  simulator : Inputs

def size (s : Stages) := SigmaSharesCost.size s.prover + SigmaSharesCost.size s.response +
  SigmaSharesCost.size s.verifier + SigmaSharesCost.size s.extractor + SigmaSharesCost.size s.simulator

noncomputable def stages (s : Stages) (left : Bool) : Fin 5 → Machine :=
  let p := s.prover
  let r := s.response
  let v := s.verifier
  let e := s.extractor
  let m := s.simulator
  ![(SigmaOrHonest.commit left p.u p.v p.h p.a p.b p.j p.k p.M p.N).M,
    (SigmaOrResponse.respond left r.h r.a r.b r.k r.M).M,
    (seq (orStage v.u v.v v.h 3 3 v.M v.N) verdict).M,
    (SigmaOrFork.fork e.u e.v e.h e.M e.N).M,
    (SigmaORView.simulator m.u m.v m.h m.a m.b m.j m.k m.M m.N).M]

theorem lift {z : Inputs → ℕ} (f : Stages → Inputs) (hle : ∀ s,SigmaSharesCost.size (f s)≤size s)
    (h : SigmaSharesCost.P z) : Poly size (fun s => z (f s)) := by
  obtain ⟨C,d,h⟩ := h
  exact ⟨C,d,fun s => (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hle s) 1) _))⟩

theorem uniform : ∃ C d : ℕ,∀ (s : Stages) (left : Bool), (∑ j,(stages s left j).cost) ≤ C*(size s+1)^d := by
  have each (left : Bool) : Poly size (fun s => ∑ j,(stages s left j).cost) := by
    have p := lift Stages.prover (by intro s;unfold size;omega) ((SigmaOrProverCost.firstP left).of_le (fun _ => Stage.cost _))
    have r := lift Stages.response (by intro s;unfold size;omega) ((SigmaOrProverCost.replyP left).of_le (fun _ => Stage.cost _))
    have three : SigmaSharesCost.P (fun _ => 3) := MerkleBounds.const _
    have last : SigmaSharesCost.P (fun _ => verdict.bound) := MerkleBounds.const _
    have v := lift Stages.verifier (by intro s;unfold size;omega)
      ((GQCost.sqStage (orP three three) last).of_le (fun _ => Stage.cost _))
    have e := lift Stages.extractor (by intro s;unfold size;omega) SigmaOrFork.uniform
    have m := lift Stages.simulator (by intro s;unfold size;omega) (simulationP.of_le (fun _ => Stage.cost _))
    have h := p.add (r.add (v.add (e.add m)))
    exact h.of_le (fun s => by simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero];rfl)
  obtain ⟨K,d,h⟩ := (each false).add (each true)
  refine ⟨K,d,fun s left => ?_⟩
  cases left
  · exact (Nat.le_add_right ..).trans (h s)
  · exact (Nat.le_add_left ..).trans (h s)
end Foundations.SigmaOrClosedCost
