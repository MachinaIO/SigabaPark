import Definitions.Def_Foundations_AKEROMPublicTrace

/-! # Separating the public DH query from an unmatched confirmation
A successful equality check on a fixed target yields either a public target
query from the actual adaptive execution or an event of mass at most T/2^n.
Choosing a public index before the run converts the first alternative to a
solver with an explicit T+1 loss. The solver receives just its indexed word.
-/
namespace Foundations.AKEROMCompletionLoss
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEConfirmation AKEROMTargetHost AKEROMTargetConfirm AKEPublicROQuery

noncomputable def runs (p : ROM.Params) (x : W) (make : W → W) (A : Machine 2) (input : W)
    (s : History) (n : ℕ) :=
  (uniformWord n).bind fun k =>
    (A.runWith (AKEConfirmation.oracle (host p x (make k)) (action p x) (some k)) input {base:=s}).map
      (fun r => (k,r.2))

private theorem measureBit {α : Type} (D : PMF α) (P : α → Prop) :
    (D.map (event P)) true=D.toOuterMeasure {r | P r} := by
  rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  congr 1;ext a;simp [event]

theorem bound {G : Type} (p : ROM.Params) (x : W) (make : W → W) (A : Machine 2) (input : W)
    (s : History) (n : ℕ) (empty : s.publicLog=[]) (recover : W → Option G) (target : G)
    (decode : recover x=some target) :
    let D := runs p x make A input s n
    D.toOuterMeasure {r | r.1∈r.2.guesses} ≤
      ((A.time+1 : ℕ):ENNReal)*(((uniformOfFintype (Fin (A.time+1))).bind fun j => D.map
        (event (fun r => (r.2.base.publicLog[j.val]?).bind recover=some target))) true) +
      (A.time:ENNReal)*((1:ENNReal)/2^n) := by
  classical
  intro D
  let Hit := {r : W × State History | x∈r.2.base.publicLog.take (A.time+1)}
  let Guess := {r : W × State History | r.1∈r.2.guesses ∧ r.2.exposed=false}
  have upper : D.toOuterMeasure {r | r.1∈r.2.guesses} ≤ D.toOuterMeasure Hit + D.toOuterMeasure Guess := by
    rw [←PMF.toOuterMeasure_apply_inter_support]
    apply (D.toOuterMeasure.mono _).trans (MeasureTheory.measure_union_le (μ:=D.toOuterMeasure) Hit Guess)
    rintro ⟨k,z⟩ ⟨guessed,h⟩
    change (k,z)∈(runs p x make A input s n).support at h
    unfold runs at h
    obtain ⟨k',_,mem⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨u,hu,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
    cases eq
    cases exposed : u.2.exposed
    · exact Or.inr ⟨guessed,exposed⟩
    · have occurs := AKEROMPublicTrace.occurs p x (make k) k A input s u hu exposed
      have len := AKEROMPublicTrace.length_bound p x (make k) k A input s u hu
      have small : u.2.base.publicLog.length≤A.time+1 := by simp [empty] at len;omega
      exact Or.inl (by simpa [Hit,List.take_of_length_le small] using occurs)
  apply upper.trans
  apply add_le_add
  · have h := loss A.time D (fun r => realize x (make r.1) r.2.base) (fun _ => x) recover
        (fun _ => target) (fun _ => decode)
    rw [measureBit] at h
    exact h
  · unfold D runs Guess
    rw [PMF.toOuterMeasure_bind_apply]
    simpa only [PMF.toOuterMeasure_map_apply,Set.preimage,Set.mem_setOf_eq,AKEROMTargetConfirm.score] using
      no_query p x make A input s n

end Foundations.AKEROMCompletionLoss
