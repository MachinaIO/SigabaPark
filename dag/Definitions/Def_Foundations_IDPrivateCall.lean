import Definitions.Def_Foundations_IDPrivateTransition
import Definitions.Def_Foundations_SigmaOrRawPairCost
/-! # Sampling and installing a verifier transition on tape
The snapshot preserves the original request and bank while the native verifier
runs. The install phase consumes a single sample from that run. -/
namespace Foundations.IDPrivateCall
open SigabaNeo Cslib IDHostCircuit ShamirRoot IDPrivateBank IDPrivateTransition MerkleBounds
noncomputable def invoke (op : Bool) (M : Machine) := if op then IDPrivateVerifier.start M else IDPrivateVerifier.finish M
noncomputable def stage (op : Bool) (i : Arg) (M : Machine) := seq ((args op (root input)).gate i)
  ⟨invoke op M,(invoke op M).cost,Nat.le_refl _⟩
noncomputable def snap (op : Bool) (i : Arg) (M : Machine) :=
  IDHostPacket.pair i.1 ((root input).gate i) (stage op i M)
noncomputable def build (op : Bool) (i : Arg) (M : Machine) :=
  let capture := snap op i M
  seq capture ((install op).gate (capture.bound,i.2))
noncomputable def draw (op : Bool) (p : ID.Params) (I : Impl ID.sig) (vk msg old : W) :=
  if op then (ID.verify1 p I vk msg).map IDPrivateVerifier.record else ID.verify2 p I vk (nth 1 old) (nth 1 msg)
def alg (op : Bool) := if op then ID.Alg.verify1 else ID.Alg.verify2
theorem call (op : Bool) (i : Arg) (p : ID.Params) (I : Impl ID.sig) (vk : W) (j : Fin i.2) (l : List W) (q : W)
    (fit : (source (ID.paramsWord p) vk j l q).length ≤ i.1) :
    (stage op i (I.machine (alg op))).M.run (source (ID.paramsWord p) vk j l q)=draw op p I vk q (l.getD j []) := by
  rw [stage,followed _ _ _ _ (arguments op i _ _ j l q fit)]
  cases op
  · exact IDPrivateVerifier.closing ..
  · exact IDPrivateVerifier.opening ..
theorem run (op : Bool) (i : Arg) (p : ID.Params) (I : Impl ID.sig) (vk : W) (j : Fin i.2) (l : List W) (q : W)
    (valid : j.val<l.length) (fit : (source (ID.paramsWord p) vk j l q).length ≤ i.1) :
    (build op i (I.machine (alg op))).M.run (source (ID.paramsWord p) vk j l q)=
      (draw op p I vk q (l.getD j [])).map (fun v => result (after op j l q v)) := by
  let M := I.machine (alg op)
  let x := source (ID.paramsWord p) vk j l q
  let u : input.D i := ⟨x,fit⟩
  have first : ((root input).gate i).M.run x=PMF.pure x := (root input).run i u
  have law : (snap op i M).M.run x=(draw op p I vk q (l.getD j [])).map (fun w => encodeTuple [x,w]) := by
    rw [snap,IDHostPacket.pair_run _ _ _ _ fit,first,PMF.pure_bind,call op i p I vk j l q fit]
  change ((snap op i M).M.andThenLin _).run x=_
  rw [Machine.run_andThenLin,law,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  have cap := IDHostPacket.size_of_support (snap op i M) x (encodeTuple [x,v]) (by rw [law];exact (PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩)
  exact installed op ((snap op i M).bound,i.2) (ID.paramsWord p) vk j l q v valid cap
abbrev Job := Arg × Machine
def price (v : Job) := size v.1+v.2.cost
theorem stage_bound (op : Bool) : Poly price (fun v => (build op v.1 v.2).bound) := by
  have scale : Poly price (fun v => size v.1) := linear (by intro v;unfold price;omega)
  have m : Poly price (fun v => v.2.cost) := linear (by intro v;unfold price;omega)
  have n : Poly price (fun v => v.1.1) := linear (by intro v;unfold price size;omega)
  have r : Poly price (fun v => v.1.2) := linear (by intro v;unfold price size;omega)
  have lift (u : WireB) : Poly price (fun v => (u.gate v.1).bound) := by
    obtain ⟨C,e,F⟩ := u.cost
    exact ((const C).mul ((scale.add (const 1)).pow e)).of_le (fun v => F v.1)
  obtain ⟨B,e,H⟩ := IDPrivateVerifier.uniform
  have cost : Poly price (fun v => (invoke op v.2).cost) := ((const B).mul ((m.add (const 1)).pow e)).of_le (by
    intro v;have h := H v.2;cases op <;> simp only [invoke,Bool.false_eq_true,ite_false,ite_true] <;> omega)
  have next : Poly price (fun v => (stage op v.1 v.2).bound) :=
    ((const 500000).mul (lift (args op (root input)))).mul cost
  have snapshot : Poly price (fun v => (snap op v.1 v.2).bound) := SigmaOrRawPairCost.pair n (lift (root input)) next
  obtain ⟨Q,f,G⟩ := (install op).cost
  have last := ((const Q).mul (((snapshot.add r).add (const 1)).pow f)).of_le fun v => G ((snap op v.1 v.2).bound,v.1.2)
  exact ((const 500000).mul snapshot).mul last
theorem uniform (op : Bool) : ∃ K d : ℕ,∀ (i : Arg) (M : Machine),(build op i M).M.cost≤K*(size i+M.cost+1)^d := by
  obtain ⟨K,d,F⟩ := stage_bound op
  exact ⟨K,d,fun i M => (build op i M).cost.trans (F (i,M))⟩
end Foundations.IDPrivateCall
