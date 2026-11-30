import Definitions.Def_Foundations_ThresholdDKGAdaptiveExecution
import Definitions.Def_Foundations_ThresholdDKGProofPipeline
import Definitions.Def_Foundations_Impl_RSAHashWires
import Definitions.Def_Foundations_CPACipher

/-! Bounded plain-model proofs submitted to the distributed board. A literal
printing machine witnesses a soundness violation for any accepted false
packet. This connects verification with the adaptive relation-filtered board
for arbitrary driver schedules and packet lengths below the soundness margin. -/
namespace Foundations.ThresholdDKGProofFilter
open SigabaNeo RSAHashWires ThresholdDKGAdaptiveExecution
variable (R : SigmaProtocol.Relation) (a : NIProof.Params) (F : Impl NIProof.sig)

def output (y : R.Y) (π : List Bool) := encodeTuple [R.encY y,π]
def budget (B : ℕ) := RSAHashWires.bound (NIProof.paramsWord R a).length B

theorem accepted (snd : NIProof.Sound R a F) (B : ℕ) (cheap : budget R a B < 2^a.secBits)
    (y : R.Y) (π : List Bool) (fit : (output R y π).length≤B) (yes : NIProof.Valid a F y π) : R.InL y := by
  classical
  by_contra no
  let x := NIProof.paramsWord R a
  let out := output R y π
  let M := RSAHashWires.machine x.length (out.map Sum.inl)
  have h := snd M
  have run : M.run x=PMF.pure out := by
    rw [RSAHashWires.run_machine _ _ _ le_rfl]
    simp [RSAHashWires.read,List.map_map,Function.comp_def]
  have win : NIProof.Wins R a F out := ⟨y,π,CPACipher.decodeArgs_encodeTuple [R.encY y,π],no,yes⟩
  have pr : prob (M.run x) (NIProof.Wins R a F)=1 := by
    simp [run,prob,PMF.toOuterMeasure_pure_apply,win]
  change WinBits a.secBits M.cost (prob (M.run x) _) at h
  rw [pr] at h
  have lo : 2^a.secBits≤M.cost := by
    unfold WinBits at h
    simp only [mul_one] at h
    exact_mod_cast h
  have hi : M.cost≤budget R a B := RSAHashWires.cost _ _ _ (by simpa [out] using fit)
  omega

open Classical in
noncomputable def check {N : ℕ} {A : Type} (y : Fin N → A → R.Y) (π : A → List Bool) (B : ℕ)
    (i : Fin N) (v : A) := decide ((output R (y i v) (π v)).length≤B ∧ NIProof.Valid a F (y i v) (π v))

theorem board {N : ℕ} {A S : Type} (y : Fin N → A → R.Y) (π : A → List Bool) (snd : NIProof.Sound R a F)
    (B : ℕ) (cheap : budget R a B < 2^a.secBits) (t r : ℕ) (env : Driver N A S) (s : State N A S) :
    execute t env (check R a F y π B) r s =
      execute t env (sound (check R a F y π B) (fun i v => R.InL (y i v))) r s := by
  have same : sound (check R a F y π B) (fun i v => R.InL (y i v))=check R a F y π B := by
    funext i v
    by_cases ok : (output R (y i v) (π v)).length≤B ∧ NIProof.Valid a F (y i v) (π v)
    · simp [sound,check,ok,accepted R a F snd B cheap _ _ ok.1 ok.2]
    · simp [sound,check,ok]
  rw [same]

end Foundations.ThresholdDKGProofFilter
