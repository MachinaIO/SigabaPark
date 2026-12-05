import Definitions.Def_Foundations_SigmaStoredOrFork
import Definitions.Def_Foundations_SigmaOrRawFields

namespace Foundations.SigmaStoredOrRoute
open SigabaNeo Cslib IDHostCircuit SigmaProtocol ShamirRoot
open SigmaOrRawFields (domain)
abbrev Word := List Bool
def response (pre z : Word) := encodeTuple [pre,z]
def pair (pre c z d w : Word) := encodeTuple [encodeTuple [c,response pre z],encodeTuple [d,response pre w]]
noncomputable def route : Wire domain :=
  let a := (root domain).atField 0
  let b := (root domain).atField 1
  ((a.atField 1).atField 0).cat (tupleW [a.atField 0,(a.atField 1).atField 1,b.atField 0,(b.atField 1).atField 1])
theorem request (N : ℕ) (pre c z d w : Word) (fits : (pair pre c z d w).length≤N) :
    (route.gate N).M.run (pair pre c z d w)=PMF.pure (pre++encodeTuple [c,z,d,w]) := by
  let x : domain.D N := ⟨_,fits⟩
  apply (route.run N x).trans
  apply congrArg PMF.pure
  change _++_ = _
  simp only [route,tuple_value,value_at,List.map_cons,List.map_nil]
  simp [root,domain,x,pair,response,nth_tuple,List.getD]
noncomputable def machine (N : ℕ) (J : Impl sig) :=
  (route.gate N).M.andThenLin (IDNativeOutput.machine (J.machine Alg.extract) false 0)
theorem recover (N : ℕ) (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (t c z d w : Word)
    (fit : (pair (encodeTuple [paramsWord R p,R.encY y,t]) c z d w).length≤N) :
    (machine N J).run (pair (encodeTuple [paramsWord R p,R.encY y,t]) c z d w)=
      extract p J y t c z d w := by
  rw [machine,Machine.run_andThenLin,request _ _ _ _ _ _ fit,PMF.pure_bind,
    ←GGMHM.encodeTuple_append' [paramsWord R p,R.encY y,t] [c,z,d,w]]
  rw [extract,out1,Impl.run,PMF.map_comp]
  exact IDNativeOutput.execution _ false 0 _
end Foundations.SigmaStoredOrRoute
