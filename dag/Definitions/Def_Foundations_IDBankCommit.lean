import Definitions.Def_Foundations_IDBankPatch
/-! # Installing a local reply in the selected physical verifier slot
The post-call packet contains the original framed request, the old slot bank
and the local reply-state pair. The new bank preserves all other slots. -/
namespace Foundations.IDBankCommit
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit MerkleBounds
open IDRequestRoute (Arg size)
noncomputable def commit : Wire IDRequestRoute.input :=
  let a := IDRequestRoute.input
  let u := root a
  let q := u.atField 0
  let old := u.atField 1
  let localResult := u.atField 2
  let newBank := IDBankPatch.patch Arg.r IDRequestRoute.pr (q.atField 0) old (localResult.atField 1)
  (localResult.atField 0).pair newBank
theorem execution (i : Arg) (q : W) (j : Fin i.r) (m answer next : W) (rows : List W)
    (nom : IDRepeatedHost.readSlot q=some (j,m)) (live : j.val<rows.length)
    (hw : (encodeTuple [q,encodeTuple rows,encodeTuple [answer,next]]).length ≤ i.N) :
    (commit.gate i).M.run (encodeTuple [q,encodeTuple rows,encodeTuple [answer,next]])=
      PMF.pure (encodeTuple [answer,encodeTuple (rows.set j next)]) := by
  let w := encodeTuple [q,encodeTuple rows,encodeTuple [answer,next]]
  let x : IDRequestRoute.input.D i := ⟨w,hw⟩
  have f (n : ℕ) : ((root IDRequestRoute.input).atField n).value i x=nth n w := value_at ..
  have sub (k n : ℕ) : (((root IDRequestRoute.input).atField k).atField n).value i x=nth n (nth k w) := (value_at ..).trans (congrArg (nth n) (f k))
  let rootW := root IDRequestRoute.input
  have idx : ((rootW.atField 0).atField 0).value i x=unary j := by
    rw [sub];simp only [w,nth_tuple,List.getD_cons_zero];rw [(IDMarkedDispatch.read_iff ..).mp nom];simp [nth_tuple,List.getD]
  have bank : (rootW.atField 1).value i x=encodeTuple rows := by rw [f];simp [w,nth_tuple,List.getD]
  have patch := IDBankPatch.value Arg.r IDRequestRoute.pr ((rootW.atField 0).atField 0) (rootW.atField 1)
    ((rootW.atField 2).atField 1) i x j rows live idx bank
  apply ((commit.run i x).trans _)
  apply congrArg PMF.pure
  change encodeTuple [((rootW.atField 2).atField 0).value i x,_]=_
  rw [patch,sub,sub];simp [w,nth_tuple,List.getD]
theorem uniform : ∃ K d : ℕ,∀ i : Arg,(commit.gate i).M.cost≤K*(size i+1)^d := commit.cost.of_le (fun i => (commit.gate i).cost)
end Foundations.IDBankCommit
