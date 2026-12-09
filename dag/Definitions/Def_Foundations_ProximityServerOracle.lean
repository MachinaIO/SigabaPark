import Definitions.Def_Foundations_ProximityPartyViews
import Definitions.Def_Foundations_IdealCipherSearch
import CslibFrontier.Probability.Uniform

/-! The complete server view of Figure 4.17, with the PRF's field-pair interface from
equation (4.46). One mask query and field arithmetic produce each public counter, both
incoming messages, and the outgoing response. Multipliers are sampled in the full field. -/
namespace Foundations.ProximityServerOracle
open Cslib Probability.PMF ProximityComparison

abbrev Transcript (P t : ℕ) := Fin t → ℕ × Coins P × ZMod P

def publish {P t : ℕ} (cnt : Fin t → ℕ) (z : Fin t → Coins P) : Transcript P t :=
  fun i => (cnt i, z i, response (z i))

def view {P t : ℕ} (cnt : Fin t → ℕ) (a b r : Fin t → ZMod P)
    (m : Fin t → ZMod P × ZMod P) : Transcript P t :=
  publish cnt (fun i => server (a i) (b i) (r i,m i))

def program {L : Type} {P t : ℕ} (cnt : Fin t → ℕ) (e : Fin t ↪ L) (a b r : Fin t → ZMod P) :
    OracleComp (fun _ : L => ZMod P × ZMod P) (Transcript P t) := do
  let m ← IdealCipherSearch.batch t (fun i => OracleComp.query (e i))
  pure (view cnt a b r m)

theorem calls {L : Type} {P t : ℕ} (cnt : Fin t → ℕ) (e : Fin t ↪ L) (a b r : Fin t → ZMod P) :
    OracleComp.IsCostBounded (fun _ : L => 1) (program cnt e a b r) t := by
  have h := IdealCipherSearch.batch_cost (spec := fun _ : L => ZMod P × ZMod P)
    (fun _ : L => 1) 1 t (fun i => OracleComp.query (e i)) (fun i => OracleComp.IsCostBounded.query _)
  simpa only [Nat.mul_one,Nat.add_zero,program] using h.bind (fun m => OracleComp.IsCostBounded.pure (view cnt a b r m) 0)

theorem run {L : Type} {P t : ℕ} (cnt : Fin t → ℕ) (e : Fin t ↪ L) (a b r : Fin t → ZMod P)
    (F : L → ZMod P × ZMod P) :
    OracleComp.interpret (m := Id) F (program cnt e a b r) = view cnt a b r (F ∘ e) := by
  simp only [program,OracleComp.interpret_bind,OracleComp.interpret_pure,IdealCipherSearch.batch_run,
    OracleComp.interpret_query]
  rfl

noncomputable def wrapper {L : Type} {P t : ℕ} [Fact P.Prime] (cnt : Fin t → ℕ) (e : Fin t ↪ L)
    (a b : Fin t → ZMod P) (F : L → ZMod P × ZMod P) :=
  (uniformOfFintype (Fin t → ZMod P)).map (fun r => OracleComp.interpret (m := Id) F (program cnt e a b r))

theorem ideal {L : Type} [Fintype L] [DecidableEq L] (P t : ℕ) [Fact P.Prime]
    (cnt : Fin t → ℕ) (e : Fin t ↪ L) (a b : Fin t → ZMod P) :
    (uniformOfFintype (L → ZMod P × ZMod P)).bind (wrapper cnt e a b) =
      (uniformOfFintype (Fin t → Coins P)).map (publish cnt) := by
  let E : ((Fin t → ZMod P × ZMod P) × (Fin t → ZMod P)) ≃ (Fin t → Coins P) :=
    { toFun := fun z i => (z.2 i,z.1 i), invFun := fun z => (fun i => (z i).2,fun i => (z i).1),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have proj := uniformOfFintype_map_comp (R := ZMod P × ZMod P) e.injective
  let k := fun m : Fin t → ZMod P × ZMod P =>
    (uniformOfFintype (Fin t → ZMod P)).map (fun r => view cnt a b r m)
  have h : (uniformOfFintype (L → ZMod P × ZMod P)).bind (wrapper cnt e a b) =
      (uniformOfFintype (Fin t → ZMod P × ZMod P)).bind k := by
    rw [← proj,PMF.bind_map]
    congr 1
    funext F
    simp only [wrapper,k,run,Function.comp_apply]
  rw [h]
  unfold k
  rw [uniformOfFintype_bind_map]
  conv_rhs => rw [← fresh_server P t a b, ← uniformOfFintype_map_equiv E, PMF.map_comp, PMF.map_comp]
  rfl

/-- Exact reduction for the real PRF transcript against a location-independent simulator. -/
theorem server_reduction {L K : Type} [Fintype L] [DecidableEq L] (P t : ℕ) [Fact P.Prime]
    (keys : PMF K) (F : K → L → ZMod P × ZMod P) (cnt : Fin t → ℕ) (e : Fin t ↪ L)
    (a b : Fin t → ZMod P) :
    (∀ r, OracleComp.IsCostBounded (fun _ : L => 1) (program cnt e a b r) t) ∧
    ((keys.map F).bind (wrapper cnt e a b) = keys.bind (fun k =>
      (uniformOfFintype (Fin t → ZMod P)).map (fun r => view cnt a b r (F k ∘ e)))) ∧
    ((uniformOfFintype (L → ZMod P × ZMod P)).bind (wrapper cnt e a b) =
      (uniformOfFintype (Fin t → Coins P)).map (publish cnt)) := by
  refine ⟨calls cnt e a b, ?_, ideal P t cnt e a b⟩
  rw [PMF.bind_map]
  congr 1
  funext k
  simp only [Function.comp_apply,wrapper,run]

end Foundations.ProximityServerOracle
