import Definitions.Def_Foundations_OkamotoCheckedCapture

/-! The sixth, internal source-initialization request fetches the current
public key while retaining the full private store on the handler tape. -/
namespace Foundations.OkamotoPrivateFetch
open SigabaNeo Cslib ShamirRoot IDHostCircuit
open SigmaOrRawFields (domain)
noncomputable def wire : Wire domain :=
  let store := (root domain).atField 1
  (store.atField 0).pair store
noncomputable def machine (N : ℕ) := (wire.gate N).M
theorem run (N : ℕ) (q pub secret : List Bool)
    (fit : (encodeTuple [q,encodeTuple [pub,secret]]).length≤N) :
    (machine N).run (encodeTuple [q,encodeTuple [pub,secret]])=PMF.pure (encodeTuple [pub,encodeTuple [pub,secret]]) := by
  let x : domain.D N := ⟨_,fit⟩
  apply (wire.run N x).trans
  apply congrArg PMF.pure
  change encodeTuple [(((root domain).atField 1).atField 0).value N x,((root domain).atField 1).value N x]=_
  simp only [value_at]
  change encodeTuple [nth 0 (nth 1 (encodeTuple [q,encodeTuple [pub,secret]])),nth 1 (encodeTuple [q,encodeTuple [pub,secret]])]=_
  simp [nth_tuple,List.getD]
theorem uniform : MerkleBounds.Poly id (fun n => (machine n).cost) := SigmaOrRawClockRules.stageCost _ wire.cost
end Foundations.OkamotoPrivateFetch
