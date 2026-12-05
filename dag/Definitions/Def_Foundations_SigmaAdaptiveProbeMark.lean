import Definitions.Def_Foundations_SigmaAdaptiveProbe

namespace Foundations.SigmaAdaptiveProbeMark
open SigabaNeo Cslib IDNamedFork IDCompiledCost SigmaAdaptiveStop
open IDBankRouting (enc)
def raw (i : Arg) (x bits : List Bool) (v : Fin i.r → C i.h) (k : ℕ) :=
  enc (IDPairLoader.outer (bits.take k) x,List.ofFn v,[])
theorem mark (i : Arg) (x bits : List Bool) (v : Fin i.r → C i.h) (j : Fin i.r) (k : ℕ)
    (fit : (IDPairLoader.outer bits x).length ≤ i.N) :
    ((SigmaAdaptiveProbe.machine i).run (raw i x bits v k)).map (fun u => decide (j.val<u.length)) =
      PMF.pure (marked i.A x bits v j k) := by
  have cap : (IDPairLoader.outer (bits.take k) x).length ≤ i.N := by
    simp [IDPairLoader.outer] at fit ⊢;omega
  simp only [raw,SigmaAdaptiveProbe.run i x (bits.take k) v cap,PMF.pure_map,unary,List.length_replicate]
  apply congrArg PMF.pure
  unfold marked
  let ws := (evaluate i.A x (bits.take k) v).2
  change decide (j.val<min i.r ws.length)=ws[j.val]?.isSome
  by_cases h : j.val<ws.length
  · simp [List.getElem?_eq_getElem h,h,j.isLt]
  · simp [List.getElem?_eq_none (by omega : ws.length≤j.val),h]
end Foundations.SigmaAdaptiveProbeMark
