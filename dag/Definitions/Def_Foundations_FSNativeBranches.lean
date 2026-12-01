import Definitions.Def_Foundations_FSReplayPass

/-! # Signature forking and repeated-identification with serialized replay passes
Both passes start the same two-port tape machine on identical private
coins and the same initial signing bank. Only the suffix of the challenge
stream changes. The identification wrapper invokes the same physical pass
once and submits its named session and response to the verifier. -/
namespace Foundations.FSNativeBranches
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay FSClockedReplay FSReplayPass Probability OracleComp
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open scoped ENNReal Real
variable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y)

noncomputable def named (cap : ℕ) (A : Machine 2) (s : Word × List (Sample p)) (answers : Fin (A.time+1) → Challenge p) :=
  (pass p ps cap I y (Classical.arbitrary (Challenge p)) A (input ps y) s.1 s.2 (List.ofFn answers)).map
    fun r => (validIndex (A.time+1) r.2.length (forkNamedPosition r),r)

theorem named_eq (cap : ℕ) (A : Machine 2) (s : Word × List (Sample p)) (answers : Fin (A.time+1) → Challenge p) :
    named ps p I y cap A s answers=PMF.pure (forkingAlgorithm (Classical.arbitrary (Challenge p)) (A.time+1)
      (fun s : Word × List (Sample p) => program (signer ps p) (check ps p I y)
        (client p cap A (input ps y) s.1) s.2) s answers) := by rw [named,correct,PMF.pure_map];rfl

noncomputable def forks (cap : ℕ) (A : Machine 2) (B : PMF (List (Sample p))) :=
  (seeds p A B).bind fun s =>
    (PMF.uniformOfFintype (Fin (A.time+1) → Challenge p)).bind fun h =>
    (PMF.uniformOfFintype (Fin (A.time+1) → Challenge p)).bind fun h' =>
    (named ps p I y cap A s h).bind fun first => match first.1 with
    | none => PMF.pure none
    | some j => (named ps p I y cap A s (Forking.splice j h h')).map fun second =>
        if second.1=some j ∧ h j≠h' j then some (j,first.2,second.2) else none

theorem forks_eq (cap : ℕ) (A : Machine 2) (B : PMF (List (Sample p))) :
    forks ps p I y cap A B=replay ps p I y (seeds p A B)
      (fun s => client p cap A (input ps y) s.1) Prod.snd A.time := by
  unfold forks replay Forking.fork
  apply congrArg (PMF.bind _);funext s
  apply congrArg (PMF.bind _);funext h
  apply congrArg (PMF.bind _);funext h'
  rw [named_eq,PMF.pure_bind]
  split <;> rename_i hpos <;> rw [hpos] <;> simp only [named_eq,PMF.pure_map] <;> rfl

noncomputable def extractor (cap : ℕ) (A : Machine 2) (B : PMF (List (Sample p))) :=
  (forks ps p I y cap A B).bind fun r => match r with
    | none => PMF.pure none
    | some (_,((_,o),_),((_,v),_)) => (extract p I y o.commitment (List.ofFn o.challenge) o.response
        (List.ofFn v.challenge) v.response).map some

theorem inversion (cap : ℕ) (A : Machine 2) (ss : SpecialSound R p I) (D : PMF (Sample p)) :
    ((freshGame ps p I y cap A D) true).toReal ≤
      (A.time+1 : ℕ)/(2:ℝ)^p.chalLen+√((A.time+1 : ℕ)*
        ((extractor ps p I y cap A (bank p A D)).toOuterMeasure {v | ∃ w, v=some w ∧ R.IsWitWord w y}).toReal) := by
  have same : extractor ps p I y cap A (bank p A D)=invert ps p I y (seeds p A (bank p A D))
      (fun s => client p cap A (input ps y) s.1) Prod.snd A.time := by
    rw [extractor,forks_eq,invert];apply congrArg (PMF.bind _);funext v;cases v <;> rfl
  rw [same];exact fresh_inversion ps p I y cap A ss D

noncomputable def identify (cap : ℕ) (A : Machine 2) (D : PMF (Sample p)) :=
  (seeds p A (bank p A D)).bind fun s =>
    (PMF.uniformOfFintype (Fin (A.time+1) → Challenge p)).bind fun h =>
      (named ps p I y cap A s h).map fun v =>
        FSIdentificationReplay.accepts p I y (List.ofFn h) v.2.2 v.2.1.1 v.2.1.2.response

theorem id_eq (cap : ℕ) (A : Machine 2) (D : PMF (Sample p)) :
    identify ps p I y cap A D=FSIdentificationReplay.attack ps p I y cap A D := by
  unfold identify FSIdentificationReplay.attack FSIdentificationReplay.identify
  simp only [named_eq,PMF.pure_map]
  unfold PMF.map
  rfl
end Foundations.FSNativeBranches
