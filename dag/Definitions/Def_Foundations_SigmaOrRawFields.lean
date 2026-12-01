import Definitions.Def_Foundations_SigmaOrRawIndex
import Definitions.Def_Foundations_SigmaOrRawOpen

/-! Install the native commitment machine behind the raw private open port.
The callback is run only once per local request and its saved state is hidden
in the tagged bank. The cap and impersonation flag determine the reply. -/
namespace Foundations.SigmaOrRawFields
open SigabaNeo Cslib IDHostCircuit ShamirRoot SigmaActiveFiveGame
def domain : Input ℕ id where
  D := fun N => {w : W // w.length≤N}
  word := fun _ x => x.val
  cap := id
  fits := fun _ x => x.property
  poly := MerkleBounds.linear (fun _ => Nat.le_succ _)
noncomputable def fields : Wire domain :=
  let u := root domain
  let result := u.atField 0
  let context := u.atField 1
  tupleW [context.atField 0,context.atField 1,result.atField 0,result.atField 1]
theorem flatten (N : ℕ) (a b c d : W) (fit : (encodeTuple [encodeTuple [c,d],encodeTuple [a,b]]).length≤N) :
    (fields.gate N).M.run (encodeTuple [encodeTuple [c,d],encodeTuple [a,b]])=PMF.pure (encodeTuple [a,b,c,d]) := by
  let x : domain.D N := ⟨_,fit⟩
  have e := fields.run N x
  have v (u : Wire domain) (k : ℕ) := value_at u k N x
  apply e.trans
  apply congrArg PMF.pure
  unfold fields
  simp only [tuple_value,List.map_cons,List.map_nil,v]
  change encodeTuple [nth 0 (nth 1 _),nth 1 (nth 1 _),nth 0 (nth 0 _),nth 1 (nth 0 _)]=_
  simp [x,domain,root,nth_tuple,List.getD]
end Foundations.SigmaOrRawFields
