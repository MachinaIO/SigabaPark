import Definitions.Def_Foundations_BLSAggregateClientLaw
import CslibFrontier.Probability.Product.Split

/-! # Lazy aggregate solver against the certified challenger -/
namespace Foundations.BLSAggregateOnline
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSSimulation BLSAggregateROM
open BLSAggregateClient BLSReference
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

noncomputable def solve (D : PMF (Entry P)) (pop : Bool) (Q N : ℕ) (pk : Key P) (u v : BasePoint)
    (A : Machine (if pop then 3 else 2)) (T : Transfer P) : PMF Word :=
  ((ProbOracleComp.runWith (memoize (fun _ : Idx P I => D)) (client P code pop Q N pk u v A) []).map
    Prod.fst).bind (output P pop T)

theorem exact_law (pop : Bool) (Q N : ℕ) (pk : Key P) (u v : BasePoint)
    (A : Machine (if pop then 3 else 2)) (T : Transfer P) :
    solve P code (privateLaw P (BLSMarking.coin Q)) pop Q N pk u v A T =
      BLSAggregateBound.solver P code pop Q N T A pk u v := by
  classical
  rw [solve,←RandomOracle.interpret_prob_eq_memoize]
  change ((Probability.PMF.pi _).bind (fun f => eval P f (client P code pop Q N pk u v A))).bind _ = _
  rw [PMF.bind_bind]
  simp_rw [fixed_law]
  let R := BLSAggregateBound.run P code pop Q N T A pk u v
  let C := fun (i : I) => (Sum.inl (none,i) : Idx P I)
  have inj : Function.Injective C := by intro a b h; simpa [C] using h
  have mk := Probability.PMF.pi_map_comp_injective (fun _ : Idx P I => BLSMarking.coin Q) inj
  have eq₁ := congrArg (fun d : PMF ((Idx P I → Bool) × (Idx P I → Scalar P)) =>
    d.bind (fun z => R (fun i => z.1 (C i)) (fun j => z.2 (.inl j)) (fun j => z.2 (.inr j))))
    (BLSOnlineReduction.table_law P (I:=Idx P I) Q)
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def,BLSOnlineReduction.unzip,Equiv.coe_fn_mk] at eq₁
  change _ = (markLaw Q).bind (fun c => (maskLaw P).bind (fun H => (maskLaw P).bind (R c H)))
  rw [show (markLaw (I:=I) Q) = (markLaw (I:=Idx P I) Q).map (fun f i => f (C i)) from mk.symm,PMF.bind_map]
  apply eq₁.trans
  apply congrArg _; funext c
  apply Probability.PMF.bind_pi_sum

end Foundations.BLSAggregateOnline
