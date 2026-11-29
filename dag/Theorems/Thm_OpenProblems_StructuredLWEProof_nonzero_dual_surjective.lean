import Definitions.Def_Open_StructuredLWEProof

open OpenProblems.StructuredLWEProof

theorem OpenProblems.StructuredLWEProof.nonzero_dual_surjective
    {q m : ℕ} [Fact (Nat.Prime q)]
    (v : Fin m → ZMod q) (hv : isNonzeroRow v) :
    Function.Surjective (fun z : Fin m → ZMod q => linearMapEval v z) := by sorry
