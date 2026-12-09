import Definitions.Def_Foundations_IDPrivatePort
/-! # Uniform cost of preserving the private verifier bank across a native call
The budget includes the input capacity, number of verifier slots, parameter
word and verifier machine. The polynomial is independent of their values. -/
namespace Foundations.IDPrivatePortCost
open SigabaNeo Cslib IDHostCircuit IDPrivateRouter IDPrivatePort MerkleBounds
abbrev Args := Job × Machine
def price (v : Args) := size v.1+v.2.cost
attribute [local irreducible] IDPrivatePort.choose IDPrivatePort.packet IDHostPacket.pair IDPrivateCall.build
private theorem costInvoke (op : Bool) (i : Job) (M : Machine) :
    (invoke op i M).bound=500000*(packet.gate i).bound*
      (IDPrivateCall.build op ((packet.gate i).bound,i.r) M).bound := rfl
private theorem costPost (ch : Fin 4) (i : Job) (M : Machine) :
    (post ch i M).bound=500000*(capture (decide (ch=2)) i M).bound*
      ((IDPrivatePort.choose ch).gate (rebudget i (capture (decide (ch=2)) i M).bound)).bound := rfl
private theorem reindexed {ι : Type} {z : ι → ℕ} (a : ι → Job)
    (u : B) (p : Poly z (fun v => size (a v))) : Poly z (fun v => (u.gate (a v)).bound) := by
  obtain ⟨Q,e,G⟩ := u.cost
  exact ((const Q).mul ((p.add (const 1)).pow e)).of_le (fun v => G (a v))
private theorem enlarged (i : Job) (n : ℕ) : size (rebudget i n)=n+i.r+i.pw.length := rfl
private theorem savedCost (op : Bool) : Poly price (fun v => (capture op v.1 v.2).bound) := by
  have n : Poly price (fun v => v.1.N) := linear (by intro v;unfold price size;omega)
  have r : Poly price (fun v => v.1.r) := linear (by intro v;unfold price size;omega)
  have pw : Poly price (fun v => v.1.pw.length) := linear (by intro v;unfold price size;omega)
  have m : Poly price (fun v => v.2.cost) := linear (by intro v;unfold price;omega)
  have s : Poly price (fun v => size v.1) := linear (by intro v;unfold price;omega)
  have lift (b : B) : Poly price (fun v => (b.gate v.1).bound) := by
    obtain ⟨C,e,F⟩ := b.cost
    exact ((const C).mul ((s.add (const 1)).pow e)).of_le (fun v => F v.1)
  have b := lift packet
  obtain ⟨K,d,F⟩ := IDPrivateCall.stage_bound op
  have call := ((const K).mul ((((b.add r).add m).add (const 1)).pow d)).of_le
    (fun v => F (((packet.gate v.1).bound,v.1.r),v.2))
  have next : Poly price (fun v => (invoke op v.1 v.2).bound) := by
    simp only [costInvoke]; exact ((const 500000).mul b).mul call
  exact SigmaOrRawPairCost.pair n (lift (root input)) next
private theorem afterCost (ch : Fin 4) (fee : Args → ℕ) (saved : Poly price fee) :
    Poly price (fun v => 500000*fee v*((IDPrivatePort.choose ch).gate (rebudget v.1 (fee v))).bound) := by
  have r : Poly price (fun v => v.1.r) := linear (by intro v;unfold price size;omega)
  have pw : Poly price (fun v => v.1.pw.length) := linear (by intro v;unfold price size;omega)
  let ix := fun v : Args => rebudget v.1 (fee v)
  have ixSize : Poly price (fun v => size (ix v)) := by
    simp only [ix,enlarged];exact (saved.add r).add pw
  have last := reindexed ix (IDPrivatePort.choose ch) ixSize
  exact ((const 500000).mul saved).mul last
theorem bound (ch : Fin 4) : Poly price (fun v => (post ch v.1 v.2).bound) := by
  simp only [costPost]
  exact afterCost ch _ (savedCost _)
end Foundations.IDPrivatePortCost
