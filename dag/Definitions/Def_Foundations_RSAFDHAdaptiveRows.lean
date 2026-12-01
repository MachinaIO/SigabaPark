import Definitions.Def_Foundations_RSAFDHLiveRow
import Definitions.Def_Foundations_FDHWholeOracle

/-! # Adaptive first-access sampling for programmed RSA-FDH rows
Every first access runs the native bounded-retry sampler on the actual challenge.
Repeats return the same entire private record, including a rejection timeout.
Any probabilistic adaptive client has the same output distribution as when all
rows are sampled independently in advance. -/
namespace Foundations.RSAFDHAdaptiveRows
open SigabaNeo Cslib ROM FDHWholeOracle
attribute [local irreducible] RSAFDHLiveRow.machine Machine.run
noncomputable def pack (B : ℕ) (w : Word) : Address B :=
  if fit : w.length≤B then ⟨⟨w.length,by omega⟩,PRF.wordFun w.length w⟩
  else ⟨0,fun j => Fin.elim0 j⟩
theorem unpack (B : ℕ) (w : Word) (fit : w.length≤B) : code B (pack B w)=w := by
  simp only [pack,dif_pos fit]
  exact PRF.funWord_wordFun w
def machineWidth (M : Bool → Machine) := (M false).time+(M true).time
noncomputable def distribution (M : Bool → Machine) (i : Word) (mark : Bool) := (M mark).run i
noncomputable def records (M : Bool → Machine) (i : Word) (mark : Bool) :=
  (distribution M i mark).map (pack (machineWidth M))
noncomputable abbrev cap (w e b T : ℕ) := machineWidth (RSAFDHLiveRow.machine w e b T)
noncomputable abbrev fresh (w e b T n y : ℕ) := distribution (RSAFDHLiveRow.machine w e b T) (RSABlinderTrial.input w n y)
noncomputable abbrev bank (w e b T n y : ℕ) := records (RSAFDHLiveRow.machine w e b T) (RSABlinderTrial.input w n y)
private theorem restore (μ : PMF Word) (B : ℕ) (fits : ∀ v∈μ.support,v.length≤B) :
    μ=(μ.map (pack B)).map (code B) := by
  rw [PMF.map_comp]
  conv_lhs => rw [←PMF.map_id μ]
  apply Probability.PMF.map_congr_on_support
  exact fun v hv => (unpack B v (fits v hv)).symm

private theorem fits (M : Bool → Machine) (mark : Bool) (x v : Word)
    (hv : v∈((M mark).run x).support) : v.length≤(M false).time+(M true).time := by
  have len := ElGamalM.length_le_time_of_mem (M mark) x v hv
  cases mark
  · exact len.trans (Nat.le_add_right ..)
  · exact len.trans (Nat.le_add_left ..)

private theorem generic {α : Type} (M : Bool → Machine) (i : Word) (d : ℕ) (marks : Fin d → Bool)
    (C : ProbOracleComp (fun _ : Fin d => Word) α) :
    ((Probability.PMF.pi (fun j => records M i (marks j))).bind
      (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun j => PMF.pure (code (machineWidth M) (f j)))) C)) =
      ((OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun j => memoize (fun x => distribution M i (marks x)) j)) C).run []).map Prod.fst := by
  exact RandomOracle.interpret_prob_eq_memoize_map (Function.Embedding.refl (Fin d)) (code (machineWidth M))
    (fun x => records M i (marks x)) (fun x => distribution M i (marks x))
    (fun x => restore _ _ (fits M (marks x) i)) C

theorem adaptive {α : Type} (w e b T n y d : ℕ) (marks : Fin d → Bool)
    (C : ProbOracleComp (fun _ : Fin d => Word) α) :
    ((Probability.PMF.pi (fun i => bank w e b T n y (marks i))).bind
      (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun i => PMF.pure (code (cap w e b T) (f i)))) C)) =
      ((OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun i => memoize (fun j => fresh w e b T n y (marks j)) i)) C).run []).map Prod.fst := by
  exact generic (RSAFDHLiveRow.machine w e b T) (RSABlinderTrial.input w n y) d marks C
end Foundations.RSAFDHAdaptiveRows
