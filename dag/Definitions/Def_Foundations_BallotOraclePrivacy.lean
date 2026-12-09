import Definitions.Def_Foundations_BallotProofGeneration
import Definitions.Def_Foundations_FiatShamirROMProgramming

/-! A compact encrypted-bit proof with an existing public random-oracle table.
The honest first commitment has point probability at most 1/q, in either branch. -/
namespace Foundations.BallotOraclePrivacy
open Cslib Probability.PMF Crypto.Protocols.SigmaProtocol SigmaCompose
open BallotProofCompression BallotProofGeneration ElGamalStatementSigma
open scoped ENNReal
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    [AddCommGroup C] [Fintype C] [DecidableEq C]
private theorem mix {A B : Type} (p : PMF A) (f : A → PMF B) (δ : ℝ≥0∞) (y : B)
    (bound : ∀ a,f a y ≤ δ) : (p.bind f) y ≤ δ := by
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' a,p a*δ := ENNReal.tsum_le_tsum (fun a => mul_le_mul_right (bound a) _)
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem atom (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (key : G) (r : ZMod q) (b : Bool) (t : First G) :
    (((bitP g ι).prover (wit r b) (choices g (encrypt g key r b))).map Prod.fst) t ≤ (q : ℝ≥0∞)⁻¹ := by
  let y := encrypt g key r b
  let P := bitP g ι
  have eq := (bit_laws g ι).2.2 _ _ (valid g ι key r b) (0:C)
  have cross : ((P.prover (wit r b) (choices g y)).map Prod.fst) =
      (P.sim (choices g y) 0).map Prod.fst := by
    rw [eq]
    simp [SigmaCompose.Protocol.view,PMF.map_comp,Function.comp_def,P,y]
  rw [cross]
  change (((uniformOfFintype C).bind fun d =>
    pair ((cp g ι).sim (choices g y).1 d) ((cp g ι).sim (choices g y).2 (0-d)) (triple d)).map Prod.fst) t ≤ _
  rw [PMF.map_bind]
  apply mix
  intro d
  rw [pair_map]
  let right := (cp g ι).sim (choices g y).2 (0-d)
  change (((uniformOfFintype (ZMod q)).map (fun z => (branch g (choices g y).1 (ι d) z,z))).bind fun a => right.map fun b' => (a.1,b'.1)) t ≤ _
  rw [PMF.bind_map]
  simp only [← PMF.bind_pure_comp,Function.comp_def]
  rw [PMF.bind_comm]
  apply mix
  intro u
  let f := fun z : ZMod q => (branch g (choices g y).1 (ι d) z,u.1)
  change ((uniformOfFintype (ZMod q)).bind (PMF.pure ∘ f)) t ≤ _
  rw [PMF.bind_pure_comp]
  apply RandomOracle.map_comp_apply_le_of_injective (μ:=uniformOfFintype (ZMod q)) (emb:=f) (g:=id)
  · intro a b h
    apply inj
    have h₁ := congrArg (fun v : First G => v.1.1) h
    exact sub_left_inj.mp h₁
  · intro a
    simp [uniformOfFintype_apply,ZMod.card]

noncomputable def real (g : G) (ι : C ↪ ZMod q) (key : G) (r : ZMod q) (b : Bool) (tab : Log G C) :=
  let y := encrypt g key r b
  ((bitP g ι).prover (wit r b) (choices g y)).bind fun row =>
    match tab.lookup (y,row.1) with
    | some c => PMF.pure (compact c (row.2 c),tab)
    | none => (uniformOfFintype C).map fun c => output y tab c (row.1,row.2 c)

theorem privacy (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (key : G) (r : ZMod q) (b : Bool) (tab : Log G C) :
    Probability.CloseTo (real g ι key r b tab) (simulated g ι (encrypt g key r b) tab)
      (tab.length*(q : ℝ≥0∞)⁻¹) := by
  rw [←fresh_law g ι key r b tab]
  let y := encrypt g key r b
  let D := (bitP g ι).prover (wit r b) (choices g y)
  let bad := {a : First G × (C → C × ZMod q × ZMod q) | ∃ e ∈ tab,e.1=(y,a.1)}
  apply (Interactive.CloseTo.bind_of_eq_on D _ _ bad ?_).mono
  · exact RandomOracle.toOuterMeasure_exists_mem_fst_eq_le
      (RandomOracle.map_comp_apply_le_of_injective (fun _ _ e => congrArg Prod.snd e)
        (atom g ι inj key r b)) tab
  · intro row _ good
    have fresh : tab.lookup (y,row.1)=none := by
      cases h : tab.lookup (y,row.1) with
      | none => rfl
      | some c =>
        obtain ⟨l,k,eq,_⟩ := List.lookup_eq_some_iff.mp h
        exact (good ⟨(_,c),eq ▸ List.mem_append_right _ (List.mem_cons_self ..),rfl⟩).elim
    simp [fresh,y] at *

end Foundations.BallotOraclePrivacy
