import Definitions.Def_Foundations_ThresholdVESSDistributed

/-! Joint VESS first message and response strategy, sampled before the common
challenge. It retains the individual bit and linking commitments across all
possible verifier challenges. -/
namespace Foundations.ThresholdVESSFirstRound
open Cslib Cslib.Probability.PMF ThresholdVESSBitPlan ElGamalStatementSigma
variable {q N k d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
abbrev BitCommit (G : Type) := (G × G) × (G × G)
abbrev Comm (G : Type) (N d : ℕ) := (Fin N × Fin d → BitCommit G) × (Fin N → G × G)
abbrev V := ThresholdVESSSigma.Transcript
def comm (v : V G q N d) : Comm G N d := (fun j => (v.1 j).1,fun j => (v.2 j).1)
abbrev Strategy (G : Type) (q N d : ℕ) :=
  (Fin N × Fin d → BitCommit G × (ZMod q → ZMod q × ZMod q × ZMod q)) ×
  (Fin N → (G × G) × (ZMod q → ZMod q))

def answer (s : Strategy G q N d) (c : ZMod q) : V G q N d :=
  (fun j => ((s.1 j).1,(s.1 j).2 c),fun j => ((s.2 j).1,(s.2 j).2 c))

theorem same (s : Strategy G q N d) (c e : ZMod q) : comm (answer s c)=comm (answer s e) := rfl

variable (g : G) (pk : Fin N → G) (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)
noncomputable def first : PMF (Strategy G q N d) := do
  let bit ← pi (fun j : Fin N × Fin d => (bitP g (Function.Embedding.refl (ZMod q))).prover
    (witness (bits d (ThresholdFeldmanSharing.share a (x j.1)).val j.2) (r j.1 j.2))
    (choices g (bitStatement pk (plan g pk x a r) j.1 j.2)))
  let linkProof ← pi (fun i : Fin N => (cp g (Function.Embedding.refl (ZMod q))).prover (fold d (r i)) (link pk x (plan g pk x a r) i))
  return (bit,linkProof)

theorem view (c : ZMod q) :
    (first g pk x a r).map (fun s => answer s c)=ThresholdVESSSigma.honest g pk x a r c := by
  classical
  unfold ThresholdVESSSigma.honest SigmaCompose.Protocol.view
  rw [pi_map,pi_map]
  simp [first,answer,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]

end Foundations.ThresholdVESSFirstRound
