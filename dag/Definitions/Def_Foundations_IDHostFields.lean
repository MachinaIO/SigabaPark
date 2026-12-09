import Definitions.Def_Foundations_IDHostCircuit
/-! # Variable tuple construction, frame lookup and inline-result decoding -/
namespace Foundations.IDHostCircuit
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open MerkleBounds ShamirRoot GGMHM GlueP ElGamalM
variable {I : Type} {z : I → ℕ} {a : Input I z}
def nth : ℕ → W → W
  | 0,w => unframe w
  | k+1,w => nth k (dropFrame w)
theorem nth_tuple (ws : List W) (k : ℕ) : nth k (encodeTuple ws)=ws.getD k [] := by
  induction k generalizing ws with
  | zero => cases ws <;> simp [nth,encodeTuple_cons,encodeTuple_nil,List.getD,unframe]
  | succ k ih =>
    cases ws with
    | nil => simpa [nth,encodeTuple_nil,dropFrame,List.getD] using ih []
    | cons w ws => simp [nth,encodeTuple_cons,ih,List.getD]
theorem value_at (u : Wire a) (k : ℕ) (i : I) (x : a.D i) : (u.atField k).value i x=nth k (u.value i x) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => exact ih (u.part false)
noncomputable def literal (a : Input I z) (w : W) : Wire a where
  value := fun _ _ => w
  gate := fun i => ⟨pM (putW 41 w) (a.cap i),_,cost_pM_le _ (loopFree_putW ..) _⟩
  run := by
    intro i x
    rw [run_pM_law _ (loopFree_putW ..) _ _ (a.fits i x),law_eq_run_of_coinFree _ (coinFree_putW ..),PMF.pure_map,run_putW]
    simp [inputStore]
  cost := (const KM).mul (((a.poly.add (const (pcount (putW (41:Fin 42) w)))).add (const 1)).pow 2)
noncomputable def Wire.frame (u : Wire a) := (u.pair u).part false
theorem frame_value (u : Wire a) (i : I) (x : a.D i) : u.frame.value i x=Turing.MultiTapeTM.frame (u.value i x) := by
  change dropFrame (encodeTuple [_,_])=_
  simp [encodeTuple_cons,encodeTuple_nil]
noncomputable def tupleW : List (Wire a) → Wire a
  | [] => literal a []
  | u::us => u.frame.cat (tupleW us)
theorem tuple_value (us : List (Wire a)) (i : I) (x : a.D i) :
    (tupleW us).value i x=encodeTuple (us.map fun u => u.value i x) := by
  induction us with
  | nil => rfl
  | cons u us ih => change u.frame.value i x++(tupleW us).value i x=_
                    rw [frame_value,ih];rfl
noncomputable def lookup (r : I → ℕ) (pr : Poly z r) (index bank : Wire a) : Wire a :=
  (index.pair bank).feed (fun i => IDHostSelect.stage ((index.pair bank).gate i).bound (r i))
    (fun i x => IDHostSelect.walk (r i) (index.value i x) (bank.value i x)) (by
      intro i x
      have H := (index.pair bank).fits i x
      change (encodeTuple [_,_]).length≤_ at H
      exact IDHostSelect.law _ _ _ _ ((Cascade.PacketRoute.field_len _ _ (by simp)).trans H)
        ((Cascade.PacketRoute.field_len _ _ (by simp)).trans H)) (by
      let n := fun i => ((index.pair bank).gate i).bound
      have hn : Poly z n := (index.pair bank).cost
      have hc : Poly z (fun i => (IDHostSelect.code (n i) (r i)).pcount) :=
        ((pr.add (const 1)).mul (((const 10).mul (hn.add (const 1))).add (const 10))).of_le (fun i => IDHostSelect.count ..)
      simp only [IDHostSelect.stage,List.length_cons,List.length_nil]
      repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
noncomputable def unpack (u : Wire a) (out state : (i : I) → a.D i → W)
    (law : ∀ i x,u.value i x=Inline.pairOut (out i x) (state i x)) : Wire a :=
  u.feed (fun i => ⟨LamportPostU.unpack (u.gate i).bound,_,LamportPostU.unpack_cost _⟩)
    (fun i x => encodeTuple [out i x,state i x]) (by intro i x;rw [law];apply LamportPostU.unpack_run;rw [← law];exact u.fits ..) (by
      have h := u.cost
      repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
end Foundations.IDHostCircuit
