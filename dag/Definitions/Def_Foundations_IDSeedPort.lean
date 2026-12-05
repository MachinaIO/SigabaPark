import Definitions.Def_Foundations_IDRawWrapper
import Definitions.Def_Foundations_IDPublicBankBoot
/-! # Initializing the saved registers from a submitted public input
The seed machine can draw coins. Initialization returns the empty reply and
stores its complete output for subsequent requests. -/
namespace Foundations.IDSeedPort
open SigabaNeo Cslib IDHostCircuit MerkleBounds
noncomputable def get : Wire IDNativeOutput.raw := ((root IDNativeOutput.raw).atField 0).atField 0
noncomputable def wrap : Wire IDNativeOutput.raw := (literal IDNativeOutput.raw []).pair (root IDNativeOutput.raw)
noncomputable def applySeed (M : Machine) (N : ℕ) :=
  (get.gate (8*(N+1))).M.andThenLin (M.andThenLin (wrap.gate M.time).M)
theorem seed (M : Machine) (N : ℕ) (q : W) (bound : q.length≤N) :
    (applySeed M N).run (IDContinuationRun.packed q [] [])=
      (M.run q).map (fun w => encodeTuple [[],w]) := by
  let src := IDContinuationRun.packed q [] []
  have room : src.length≤8*(N+1) := by simp only [src,IDContinuationRun.packed,GGMRoutine.len_pair,List.length_nil];omega
  let d : IDNativeOutput.raw.D (8*(N+1)) := ⟨src,room⟩
  have head : (get.gate (8*(N+1))).M.run src=PMF.pure q := by
    apply (get.run _ d).trans
    apply congrArg PMF.pure
    simp [get,value_at,root,IDNativeOutput.raw,d,src,IDContinuationRun.packed,nth_tuple,List.getD]
  rw [applySeed,Machine.run_andThenLin,head,PMF.pure_bind,Machine.run_andThenLin,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  exact wrap.run M.time ⟨w,MLoop.length_le_time_of_mem_run M _ _ hw⟩
theorem price : ∃ K d : ℕ,∀ (M : Machine) (N : ℕ),(applySeed M N).cost≤K*(M.cost+N+1)^d := by
  let sz := fun v : Machine × ℕ => v.1.cost+v.2
  have a : Poly sz (fun v => v.1.cost) := linear (by intro v;unfold sz;omega)
  have n : Poly sz Prod.snd := linear (by intro v;unfold sz;omega)
  have t := a.of_le (f:=fun v => v.1.time) (fun v => Nat.le_add_right ..)
  have gate (W : Wire IDNativeOutput.raw) (f : Machine × ℕ → ℕ) (p : Poly sz f) :
      Poly sz (fun i => (W.gate (f i)).M.cost) := by
    obtain ⟨K,d,F⟩ := W.cost
    exact ((const K).mul ((p.add (const 1)).pow d)).of_le (fun i => (W.gate _).cost.trans (F _))
  have ge := gate get _ ((const 8).mul (n.add (const 1)))
  have wr := gate wrap _ t
  have after := (((const 500000).mul a).mul wr).of_le
    (fun v => Machine.cost_andThenLin_le_mul v.1 (wrap.gate v.1.time).M)
  have whole := (((const 500000).mul ge).mul after).of_le
    (fun v => Machine.cost_andThenLin_le_mul (get.gate (8*(v.2+1))).M (v.1.andThenLin (wrap.gate v.1.time).M))
  obtain ⟨K,d,H⟩ := whole
  exact ⟨K,d,fun M N => H (M,N)⟩
end Foundations.IDSeedPort
