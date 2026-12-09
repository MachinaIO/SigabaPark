import Definitions.Def_Foundations_ThresholdBLSProductMatrix

/-! A width-only polynomial covers every matrix entry and the entire list of modular product jobs. -/
namespace Foundations.ThresholdBLSProductCost
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib NumberKit MerkleBounds
open ThresholdBLSProductMatrix GenericThresholdSig
structure Input where
  q : ℕ
  nz : NeZero q
  n : ℕ
  w : ℕ
  fs : List (Fin n → ZMod q)
instance (i : Input) : NeZero i.q := i.nz
def size (i : Input) := i.w+i.n+i.fs.length

theorem queue_size (i : Input) :
    ThresholdBLSProductQueue.size (table i.w i.fs)=i.fs.length*(i.n*(2*i.w+2*i.w+8)+10) := by
  have len (x : List Bool) : (frameBody x).length=2*x.length := by induction x <;> simp_all [frameBody,Nat.mul_add]
  simp [ThresholdBLSProductQueue.size,table,ThresholdBLSMaskChoice.size,ThresholdBLSProductQueue.framed,
    ThresholdBLSProductTape.entry,List.map_map,Function.comp_def,len,Nat.mul_comm]
  exact Or.inl (by ring)

theorem uniform : ∃ C e : ℕ,∀ i : Input,(machine i.w i.fs).cost≤C*(size i+1)^e := by
  change Poly size _
  have hn : Poly size Input.n := linear (by intro i;unfold size;omega)
  have hw : Poly size Input.w := linear (by intro i;unfold size;omega)
  have hr : Poly size (fun i => i.fs.length) := linear (by intro i;unfold size;omega)
  have hq : Poly size (fun i => (ThresholdBLSProductQueue.machine i.n (table i.w i.fs)).cost) := by
    apply Poly.of_le _ (fun i => ThresholdBLSProductQueue.cost ..)
    simp only [queue_size]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
  have hp : Poly size (fun i => (ThresholdPowerProductTape.machine i.w i.q (List.replicate i.n [true])).cost) := by
    apply Poly.of_le _ (fun i => ThresholdPowerProductTape.cost ..)
    simp only [ThresholdPowerProductTape.work,ThresholdBLSProductTape.work_count,List.length_replicate]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
  have hid := ((MerkleBounds.const GGMHM.KM).mul (((hr.mul (((MerkleBounds.const 2).mul hw).add (MerkleBounds.const 1))).add (MerkleBounds.const 2)).pow 2)).of_le
    (fun i => GGMHM.cost_idM_le (i.fs.length*(2*i.w+1)))
  have hlim : Poly size (fun i => room i.w i.n i.fs.length) :=
    hr.mul (((MerkleBounds.const 2).mul (hn.mul hw)).add (MerkleBounds.const 1))
  exact KeyGenTape.seqCost hq (BlameTape.map_cost hp hid hlim hr)

end Foundations.ThresholdBLSProductCost
