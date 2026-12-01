import Definitions.Def_Foundations_FSClosedSimulation
import Definitions.Def_Foundations_FDHRuntimeWires

/-! A Boolean membership checker on raw relation requests suffices for the
closed simulated experiment. Only the public statement survives the filter. -/
namespace Foundations.FSNativeAdmission
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedDispatcher
open IDHostCircuit FDHRuntimeWires ShamirRoot Cascade.PacketChain
noncomputable def keep := IDMarkedDispatch.choose (field 0) (literal FDHRuntimeWires.input [true])
  ((literal FDHRuntimeWires.input [true]).cat ((field 1).atField 1)) (literal FDHRuntimeWires.input [])
noncomputable def checker (C : Machine) (T : ℕ) :=
  chain (IDHostPacket.dup T) fun n => chain (first n (box C)) keep.gate

theorem keep_law (N : ℕ) (b q : Word) (fit : (encodeTuple [b,q]).length≤N) :
    (keep.gate N).M.run (encodeTuple [b,q])=PMF.pure (if b=[true] then true::nth 1 q else []) := by
  let d : FDHRuntimeWires.input.D N := ⟨_,fit⟩
  change (keep.gate N).M.run (FDHRuntimeWires.input.word N d)=_
  rw [keep.run]
  change PMF.pure (if (field 0).value N d=[true] then [true]++((field 1).atField 1).value N d else [])=_
  simp [field,value_at,FDHRuntimeWires.raw,root,FDHRuntimeWires.input,d,nth_tuple,List.getD]

private theorem source {Z : Type} (e : Z ↪ Word) (w : Word) (z : Z) (h : decodeBy e w=some z) : e z=w := by
  classical
  unfold decodeBy at h
  split at h
  · rename_i ex
    exact Option.some.inj h ▸ Classical.choose_spec ex
  · contradiction

theorem fields {R : Relation} (q : Word) (x : R.X) (y : R.Y) (h : request R q=some (x,y)) :
    q=encodeTuple [R.encX x,R.encY y] := by
  classical
  simp only [FiatShamirROMProgramming.request,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,can,h⟩ := h
  split at h
  · rename_i a b
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,v,hv,h⟩ := h
    split at h
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have eq := (EtM.decodeArgs_some can).2
      simpa [source _ _ _ hu,source _ _ _ hv] using eq.symm
    · contradiction
  · contradiction

def Decides (R : Relation) (C : Machine) (T : ℕ) := ∀ q : Word,q.length≤T →
  C.run q=PMF.pure (if (request R q).isSome then [true] else [])

theorem admission (R : Relation) (C : Machine) (T : ℕ) (correct : Decides R C T) :
    Admission R (checker C T).M T := by
  intro q hq
  apply pure_chain _ _ _ _ (IDHostPacket.dup_run T q hq)
  intro fit
  apply pure_chain _ _ _ _ (ShamirRoot.carried _ (box C) q _ [q] fit (correct q hq))
  intro fit'
  rw [keep_law _ _ _ fit']
  cases h : request R q with
  | none => simp [tag,h]
  | some r =>
    rcases r with ⟨x,y⟩
    have eq := fields q x y h
    simp only [tag,h,Option.map_some,Option.getD_some,Option.isSome_some,ite_true]
    rw [eq,nth_tuple];rfl

theorem price : ∃ K d : ℕ,∀ (C : Machine) (T : ℕ), (checker C T).M.cost≤K*(T+C.cost+1)^d := by
  let size := fun i : ℕ × Machine => i.1+i.2.cost
  let D := fun i : ℕ × Machine => IDHostPacket.dup i.1
  have n : MerkleBounds.Poly size Prod.fst := MerkleBounds.linear (by intro;dsimp [size];omega)
  have c : MerkleBounds.Poly size (fun i => i.2.cost) := MerkleBounds.linear (by intro;dsimp [size];omega)
  have dup : MerkleBounds.Poly size (fun i => (D i).bound) := by
    simp only [D,IDHostPacket.dup,IDHostPacket.dupP,SigabaNeo.Tape.Prog.pcount,GGMHM.pcount_frmL]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow
  let H := fun i : ℕ × Machine => first (D i).bound (box i.2)
  have h : MerkleBounds.Poly size (fun i => (H i).bound) := by
    exact (((MerkleBounds.const 4).mul dup).add (MerkleBounds.const 15921400)).mul c
  obtain ⟨k,d,cost⟩ := keep.cost
  have final := ((MerkleBounds.const k).mul ((h.add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => cost (H i).bound)
  obtain ⟨K,d,bd⟩ := ((MerkleBounds.const 500000).mul dup).mul (((MerkleBounds.const 500000).mul h).mul final)
  exact ⟨K,d,fun C T => (checker C T).cost.trans (bd (T,C))⟩

end Foundations.FSNativeAdmission
