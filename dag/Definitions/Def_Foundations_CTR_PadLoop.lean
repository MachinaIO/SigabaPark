import Definitions.Def_Foundations_CTR_Impl
import Definitions.Def_Foundations_WinternitzBatch
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Counter-mode pad evaluation with a single PRF machine

The input queue contains the framed calls for successive counter values. The machine
returns the auxiliary word and the PRF outputs in call order. The state and clock
bounds include the entire queue and use a fixed sixth power of the base PRF cost.
-/
namespace Foundations.CTRPad
open SigabaNeo Cslib Turing CTRI MerkleBounds

def width (q : PRF.Params) := XBd q + q.outLen

noncomputable def eval (q : PRF.Params) (l count : ℕ) (f : Impl PRF.sig) :=
  WinternitzBatch.machine (f.machine PRF.Alg.eval) l (width q) count

theorem eval_run (q : PRF.Params) (l count : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (hm : 0 < q.outLen)
    (k x a : List Bool) (hk : k.length = q.keyLen) (ha : a.length ≤ l) :
    (eval q l count f).run (WinternitzBatch.state a (calls q count k x) []) =
      PMF.pure (encodeTuple [a,encodeTuple ((calls q count k x).map (outF (f.machine PRF.Alg.eval)))]) := by
  let js := calls q count k x
  have h := hM_calls q count f hf hm k hk x
  have hj (c : List Bool) (hc : c ∈ js) : c.length ≤ width q := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    simp only [PRFMAC.length_three, hk, length_ctrW',width,XBd]
    omega
  simpa only [js,eval,List.map_id_fun, List.map_id] using
    WinternitzBatch.run_jobs (f.machine PRF.Alg.eval) id (outF (f.machine PRF.Alg.eval))
      (fun c => c ∈ js) a js l (width q) count ha (by simp [js,calls]) (fun _ hc => hc) hj
      (fun c hc => by rw [(h c hc).2]; unfold width; omega) (fun c hc => (h c hc).1)

structure Index where
  q : PRF.Params
  auxLen : ℕ
  count : ℕ

def size (i : Index) := (PRF.paramsWord i.q).length+i.q.keyLen+i.q.inLen+i.q.outLen+i.auxLen+i.count

/-- The fixed exponent is independent of the number of counter blocks. -/
theorem cost : ∃ K D : ℕ, ∀ i : Index, ∀ f : Impl PRF.sig,
    (eval i.q i.auxLen i.count f).cost ≤ K*(size i+1)^D*(PRF.cost f)^6 := by
  have hw : Poly size (fun i => width i.q) := by
    have a : Poly size (fun i => (PRF.paramsWord i.q).length) := linear fun i => by unfold size; omega
    have b : Poly size (fun i => i.q.keyLen) := linear fun i => by unfold size; omega
    have c : Poly size (fun i => i.q.inLen) := linear fun i => by unfold size; omega
    have d : Poly size (fun i => i.q.outLen) := linear fun i => by unfold size; omega
    exact (((((const 2).mul a).add ((const 2).mul b)).add ((const 2).mul c)).add (const 3)).add d
  have hl : Poly size Index.auxLen := linear fun i => by unfold size; omega
  have hc : Poly size Index.count := linear fun i => by unfold size; omega
  let N := fun i : Index => WinternitzBatch.cap i.auxLen (width i.q) i.count
  have hN : Poly size N :=
    (const 20).mul ((hl.add ((hc.add (const 1)).mul (((const 2).mul hw).add (const 1)))).add (const 1))
  have hs : Poly size (fun i => WinternitzBatch.stepCost (width i.q) (N i)) := by
    unfold WinternitzBatch.stepCost
    repeat' first | with_reducible apply const | with_reducible exact hw | with_reducible exact hN | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  have hF : Poly size (fun i => LamportMap.finCost (N i)) := by
    unfold LamportMap.finCost
    repeat' first | with_reducible apply const | with_reducible exact hN | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  obtain ⟨K,D,h⟩ := (const GGMHM.KL).mul (((((hN.add hc).add hs).add hF).add (const 1)).pow 8)
  exact ⟨K,D,fun i f => (WinternitzBatch.cost ..).trans (Nat.mul_le_mul_right _ (h i))⟩

end Foundations.CTRPad
