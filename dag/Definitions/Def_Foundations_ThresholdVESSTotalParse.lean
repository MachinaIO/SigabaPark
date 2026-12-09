import Definitions.Def_Foundations_ThresholdVESSMalformedRoutes

/-! Nested total decoding into the verifier packet while retaining the
original proof, modular board and shared oracle state. -/
namespace Foundations.ThresholdVESSTotalParse
open SigabaNeo Cslib ShamirRoot Cascade.PacketChain Cascade.PacketRoute
open ThresholdVESSMalformedRoutes
open ThresholdVESSFixedProof (salt raw)
abbrev W := List Bool
noncomputable def fields (proof tail st : W) := [ThresholdVESSFixedProof.field proof 0,ThresholdVESSFixedProof.field proof 1,
  ThresholdVESSFixedProof.field proof 2,ThresholdVESSFixedProof.field proof 3,salt proof,proof,tail,st]
noncomputable def stage (D : ℕ) :=
  chain (dup D) fun c => chain (first c (SigmaParallel.stage (ThresholdVESSNormalizeEnvelope.machine c))) fun c =>
  chain (unpair c) fun c => chain (exchange c) fun c =>
  chain (first c (SigmaParallel.stage (ThresholdVESSNormalizeTranscript.machine c))) unfour

theorem length (n : ℕ) (z : W) : (decodeTuple n z).length=n := by
  unfold decodeTuple
  split
  · rename_i h;exact (Classical.choose_spec h).1
  · simp

theorem two (proof : W) : decodeTuple 2 proof=[salt proof,raw proof] := by
  obtain ⟨a,b,h⟩ := List.length_eq_two.mp (length 2 proof)
  simp [ThresholdVESSFixedProof.salt,ThresholdVESSFixedProof.raw,h]
theorem four (p : W) : decodeTuple 4 (raw p)=[ThresholdVESSFixedProof.field p 0,ThresholdVESSFixedProof.field p 1,
    ThresholdVESSFixedProof.field p 2,ThresholdVESSFixedProof.field p 3] := by
  obtain ⟨a,b,c,d,h⟩ := List.length_eq_four.mp (length 4 (raw p))
  simp [ThresholdVESSFixedProof.field,h]

theorem run (D : ℕ) (proof tail st : W) (hi : (encodeTuple [proof,tail,st]).length≤D) :
    (stage D).M.run (encodeTuple [proof,tail,st])=PMF.pure (encodeTuple (fields proof tail st)) := by
  apply pure_chain _ _ _ _ (dup_run _ _ _ _ hi)
  intro h
  generalize he : (dup D).bound = cap at h ⊢
  have pre := first_run _ (SigmaParallel.stage (ThresholdVESSNormalizeEnvelope.machine cap)) proof [proof,tail,st] h
  simp only [SigmaParallel.stage,ThresholdVESSNormalizeEnvelope.law _ _ ((field_len _ _ (List.Mem.head _)).trans h),PMF.pure_map,two] at pre
  apply pure_chain _ _ _ _ pre
  intro h'
  have u := unpair_run _ _ _ _ _ h'
  rw [←GGMHM.encodeTuple_append'] at u
  apply pure_chain _ _ _ _ u
  intro mid
  apply pure_chain _ _ _ _ (exchange_run _ _ _ _ _ _ mid)
  intro bound
  generalize hc : (exchange _).bound = lim at bound ⊢
  have next := first_run _ (SigmaParallel.stage (ThresholdVESSNormalizeTranscript.machine lim)) (raw proof) [salt proof,proof,tail,st] bound
  simp only [SigmaParallel.stage,ThresholdVESSNormalizeTranscript.law _ _ ((field_len _ _ (List.Mem.head _)).trans bound),PMF.pure_map,four] at next
  apply pure_chain _ _ _ _ next
  intro finish
  exact (unfour_run _ _ _ _ _ _ finish).trans (congrArg PMF.pure (GGMHM.encodeTuple_append' _ _).symm)
end Foundations.ThresholdVESSTotalParse
