import Definitions.Def_Foundations_FSPhysicalFork
import Definitions.Def_Foundations_FSNativeBranches

/-! # Signature transcript pairs from the banked ROM fork controller
The controller's output contains the named index and both accepted Fiat–Shamir
transcripts, including the commitment, challenge and response used by the
Sigma extractor. Equality is with the fork of the stable signature replay. -/
namespace Foundations.FSSerializedFork
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay FSClockedReplay Probability OracleComp
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
abbrev Log (p : SigmaProtocol.Params) := (Option ℕ × Outcome Word Word (Challenge p) Word) × List Word
def view (p : SigmaProtocol.Params) (v : Log p) := encodeTuple [v.1.2.commitment,List.ofFn v.1.2.challenge,v.1.2.response]
def report (p : SigmaProtocol.Params) {r : ℕ} (o : Option (Fin r × Log p × Log p)) :=
  FSPhysicalFork.extracted (o.map (fun z => (z.1,view p z.2.1,view p z.2.2)))
variable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y)
noncomputable def trace (cap : ℕ) (A : Machine 2) (s : Word × List (Sample p)) :=
  forkingAlgorithm (Classical.arbitrary (Challenge p)) (A.time+1)
    (fun x : Word × List (Sample p) => program (signer ps p) (check ps p I y) (client p cap A (input ps y) x.1) x.2) s
noncomputable def algorithm (cap : ℕ) (A : Machine 2) (coins : Word) (bank : List (Sample p)) (a : FSPhysicalFork.V (A.time+1) p.chalLen) :=
  let x := trace ps p I y cap A (coins,bank) a
  (x.1,view p x.2)
theorem law (cap : ℕ) (A : Machine 2) (D : PMF (Sample p)) :
    (uniformWord A.time).bind (fun coins => (bank p A D).bind (fun samples =>
      (Forking.fork (PMF.pure samples) (algorithm ps p I y cap A coins)).map FSPhysicalFork.extracted))=
    (FSNativeBranches.forks ps p I y cap A (bank p A D)).map (report p) := by
  rw [FSNativeBranches.forks_eq,PMF.bind_comm (uniformWord A.time) (bank p A D)]
  unfold replay seeds Forking.fork
  simp only [Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.pure_bind,PMF.bind_bind,PMF.bind_map,
    PMF.map_bind,PMF.pure_map,Function.comp_def]
  apply congrArg (PMF.bind _);funext vs
  apply congrArg (PMF.bind _);funext c
  apply congrArg (PMF.bind _);funext a
  apply congrArg (PMF.bind _);funext b
  simp only [algorithm,trace,report]
  generalize forkingAlgorithm (Classical.arbitrary (Challenge p)) (A.time+1)
    (fun s : Word × List (Sample p) => program (signer ps p) (check ps p I y)
      (client p cap A (input ps y) s.1) s.2) (c,vs) a = first
  cases e : first.1 with
  | none => rfl
  | some j =>
    apply congrArg PMF.pure
    apply congrArg FSPhysicalFork.extracted
    rw [apply_ite (Option.map _)]
    split <;> rename_i h
    · cases h
    · cases h
      split_ifs
      · rename_i h
        exact (if_pos (by exact h)).trans (by rfl)
      · rename_i h
        exact (if_neg (by exact h)).trans (by rfl)
end Foundations.FSSerializedFork
