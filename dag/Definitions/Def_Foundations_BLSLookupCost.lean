import Definitions.Def_Foundations_BLSRecognizedLookup

/-! # Uniform cost of a recognized private BLS table access -/
namespace Foundations.BLSLookupCost
open SigabaNeo Cslib ROM Pairing BLSRecognition BLSPrivateLookup BLSRecognizedLookup
open MerkleBounds ShamirRoot
structure Args where
  p : Certified.Params
  Q : ℕ
  t : ℕ
  L : ℕ
  N : ℕ

def size (x : Args) := BLSEntryMachine.widthOf (x.Q+1)+BLSEntryMachine.widthOf x.p.val.q+x.t+x.L+x.N

theorem lookup_cost : Poly size (fun i => (lookup i.p i.Q i.t i.L i.N).bound) := by
  have hm : Poly size (fun i => BLSEntryMachine.widthOf (i.Q+1)) := linear (by intro i; unfold size;omega)
  have hq : Poly size (fun i => BLSEntryMachine.widthOf i.p.val.q) := linear (by intro i; unfold size;omega)
  have ht : Poly size Args.t := linear (by intro i; unfold size;omega)
  have hl : Poly size Args.L := linear (by intro i; unfold size;omega)
  have hn : Poly size Args.N := linear (by intro i; unfold size;omega)
  have he : Poly size (fun i => entryBound i.p i.L) := ((MerkleBounds.const 2).mul (hl.add hq)).add (MerkleBounds.const _)
  have hb : Poly size (fun i => packetBound i.p i.L i.N) := (MerkleBounds.const 8).mul
    ((((hn.mul (((MerkleBounds.const 2).mul he).add (MerkleBounds.const 1))).add hl).add hq).add (MerkleBounds.const 4))
  have hs := BLSEntryMachine.stages _ _ _ hm hq ht
  have hc : Poly size (fun i => (BLSCacheMachine.machine (entryBound i.p i.L) i.N
      (BLSCacheMachine.room (entryBound i.p i.L) i.N)).cost) := by
    apply Poly.of_le _ (fun i => BLSCacheMachine.cost _ _)
    unfold BLSCacheMachine.room
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  unfold lookup BLSPrivateLookup.stage
  apply GQCost.sqStage _ (GQCost.sqStage _ (GQCost.sqStage _ hc))
  · unfold first Carry.onFirstFactor
    exact (((MerkleBounds.const 4).mul hb).add (MerkleBounds.const _)).mul hs
  all_goals simp only [unpack,pack,Cascade.PacketRoute.route,flatten,format,Yao.PrepWriter.tuple,
    Yao.PrepWriter.cat,Yao.PrepWriter.framed,Yao.PrepWriter.lit,Cascade.PacketRoute.field,
    Yao.PrepWriter.slice,List.length_cons,List.length_nil]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem uniform : ∃ K d : ℕ, ∀ (I : Type) (x : Args) (code : I ↪ Word) (R : Message code) (B : ℕ),
    (guarded x.p R x.Q x.t x.L x.N B).M.cost ≤ K*(size x + R.machine.cost+B+1)^d := by
  obtain ⟨k,d,h⟩ := BLSAdmission.cost
  let sz := fun v : Args × ℕ × ℕ => size v.1+v.2.1+v.2.2
  have hr : Poly sz (fun v => v.2.1) := linear (by intro v;dsimp [sz];omega)
  have hb : Poly sz (fun v => v.2.2) := linear (by intro v;dsimp [sz];omega)
  obtain ⟨k',d',hc⟩ := lookup_cost
  have hl : Poly sz (fun v => (lookup v.1.p v.1.Q v.1.t v.1.L v.1.N).bound) := by
    refine ⟨k',d',fun v => (hc _).trans ?_⟩
    gcongr; dsimp [sz]; omega
  obtain ⟨K,D,hh⟩ := (MerkleBounds.const k).mul ((((hr.add hb).add hl).add (MerkleBounds.const 1)).pow d)
  exact ⟨K,D,fun I x code R B => (h _ R B (lookup x.p x.Q x.t x.L x.N)).trans (hh (x,R.machine.cost,B))⟩

end Foundations.BLSLookupCost
