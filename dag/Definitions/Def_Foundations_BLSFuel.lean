import Definitions.Def_Foundations_BLSSharedHost

/-! # A finite query budget preserves the entire BLS simulation
Fuel is consumed only by external queries. Random transitions have weight zero.
The conclusion preserves both the answer and the private application state. -/
namespace Foundations.BLSFuel
open SigabaNeo Cslib ROM
variable {K S X : Type} {spec : OracleSpec K}

noncomputable def guard (cost : K → ℕ) (O : (q : K) → StateT S PMF (spec q))
    (fallback : (q : K) → spec q) (q : K) (state : ℕ × S) : PMF (spec q × (ℕ × S)) :=
  if cost q ≤ state.1 then (O q state.2).map (fun z => (z.1,state.1-cost q,z.2))
  else PMF.pure (fallback q,state)

def project {Y : Type} (z : Y × (ℕ × S)) := (z.1,z.2.2)

theorem bounded (cost : K → ℕ) (O : (q : K) → StateT S PMF (spec q))
    (fallback : (q : K) → spec q) {C : OracleComp spec X} {n : ℕ} (h : C.IsCostBounded cost n)
    (g : ℕ) (s : S) (hg : n≤g) :
    ((OracleComp.interpret (m:=StateT (ℕ × S) PMF) (guard cost O fallback) C).run (g,s)).map project =
      (OracleComp.interpret O C).run s := by
  induction h generalizing g s with
  | pure a n => simp [project]
  | liftBind q cont n _ ih =>
    have hq : cost q≤g := by omega
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
      Probability.PMF.monad_bind_eq_bind,guard,if_pos hq,PMF.bind_map,PMF.map_bind]
    apply congrArg _
    funext z
    exact ih z.1 _ z.2 (by omega)

def external {K : Type} (q : ℕ ⊕ K) : ℕ := Sum.elim (fun _ => 0) (fun _ => 1) q

noncomputable def port (O : (q : K) → StateT S PMF (spec q)) (fallback : (q : K) → spec q)
    (q : K) (s : ℕ × S) := guard (fun _ => 1) O fallback q s

theorem run (O : (q : K) → StateT S PMF (spec q)) (fallback : (q : K) → spec q)
    {C : ProbOracleComp spec X} {n : ℕ} (h : C.IsQueryBounded n) (g : ℕ) (s : S) (hg : n≤g) :
    (ProbOracleComp.runWith (port O fallback) C (g,s)).map project = ProbOracleComp.runWith O C s := by
  let base := OracleComp.sumHandler (fun i => StateT.lift (ProbComp.unifOracle i)) O
  let fb : (j : ℕ ⊕ K) → probOracleSpec spec j := fun j => match j with | .inl _ => 0 | .inr q => fallback q
  have eq : guard external base fb =
      OracleComp.sumHandler (fun i => StateT.lift (ProbComp.unifOracle i)) (port O fallback) := by
    funext q st
    rcases st with ⟨g,s⟩
    cases q with
    | inl i =>
      simp only [guard,external,Sum.elim_inl,Nat.zero_le,if_true,Nat.sub_zero,base,OracleComp.sumHandler]
      change ((ProbComp.unifOracle i).map (·,s)).map _ = _
      rw [PMF.map_comp];rfl
    | inr q => rfl
  have hh := bounded external base fb h g s hg
  rw [eq] at hh
  exact hh

end Foundations.BLSFuel
