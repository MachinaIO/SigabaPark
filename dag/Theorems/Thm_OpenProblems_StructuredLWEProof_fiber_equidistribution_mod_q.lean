import Definitions.Def_Open_StructuredLWEProof

open OpenProblems.StructuredLWEProof

theorem OpenProblems.StructuredLWEProof.fiber_equidistribution_mod_q
    {q m : ℕ} [Fact (Nat.Prime q)]
    (v : Fin m → ZMod q) (hv : isNonzeroRow v) (y1 y2 : ZMod q) :
    (Finset.univ.filter (fun z : Fin m → ZMod q => linearMapEval v z = y1)).card =
    (Finset.univ.filter (fun z : Fin m → ZMod q => linearMapEval v z = y2)).card := by sorry
