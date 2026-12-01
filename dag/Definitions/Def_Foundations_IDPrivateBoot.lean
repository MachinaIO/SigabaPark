import Definitions.Def_Foundations_IDPrivatePort
import Definitions.Def_Foundations_IDRuntimeWrapper
/-! # Initializing the four-channel private bank before key generation
The marked client reads its public key from the challenger's input. Every
local verifier starts with an unused slot and impersonation initially disabled. -/
namespace Foundations.IDPrivateBoot
open SigabaNeo Cslib IDHostCircuit IDPrivateRouter MerkleBounds
def empty (r : ℕ) : List W := List.replicate r []
theorem empty_len (r : ℕ) : (encodeTuple (empty r)).length=r := by
  induction r with
  | zero => rfl
  | succ r ih => change (false :: encodeTuple (empty r)).length = r+1; simp [ih]
noncomputable def seed : B := tupleW [(root input).atField 1,literal input [false],
  IDCheckedRegisters.param input (fun i => encodeTuple (empty i.r))
    (by simpa only [empty_len] using rprice)]
noncomputable def code (i : Job) (I : Impl ID.sig) (lim : ℕ) : IDRawWrapper.Code 4 4 :=
  ⟨fun ch => ((decision ch).gate i).M,
    fun ch => (IDPrivatePort.post ch i (I.machine (IDPrivateCall.alg (decide (ch=2))))).M,id,lim⟩
noncomputable def machine (i : Job) (I : Impl ID.sig) (lim : ℕ) (A : Machine 4) :=
  IDRuntimeWrapper.machine (code i I lim) (seed.gate i).M i.N 0 A
attribute [local irreducible] IDPrivatePort.post IDPrivateRouter.decision IDRuntimeWrapper.machine
theorem seeded (i : Job) (p : ID.Params) (vk : W) (hx : (IDRelayGame.input p vk).length ≤ i.N) :
    (seed.gate i).M.run (IDRelayGame.input p vk)=PMF.pure (state vk false (empty i.r)) := by
  let d : input.D i := ⟨_,hx⟩
  apply (seed.run i d).trans
  apply congrArg PMF.pure
  have base : (root input).value i d=IDRelayGame.input p vk := rfl
  simp only [seed,tuple_value,List.map_cons,List.map_nil,value_at,base,IDRelayGame.input,nth_tuple,
    List.getD_cons_zero,List.getD_cons_succ];rfl
theorem run (i : Job) (p : ID.Params) (I : Impl ID.sig) (lim : ℕ) (A : Machine 4) (vk : W)
    (hx : (IDRelayGame.input p vk).length ≤ i.N) {τ : Type} (O : Fin 4 × W → StateT τ PMF W) (t : τ) :
    (machine i I lim A).runWith O (IDRelayGame.input p vk) t =
      (A.runWith (IDRawWrapper.joint (code i I lim) O) (IDRelayGame.input p vk)
        (state vk false (empty i.r),t)).map (fun a => (a.1,a.2.2)) := by
  rw [machine,IDRuntimeWrapper.run _ _ _ _ _ _ _ hx,seeded _ _ _ hx,PMF.pure_bind]
end Foundations.IDPrivateBoot
