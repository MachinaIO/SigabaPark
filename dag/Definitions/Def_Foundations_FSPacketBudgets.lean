import Definitions.Def_Foundations_FSForkController
import Definitions.Def_Foundations_FSHVZKResume
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform compiled-tape costs of the ROM fork and transcript controllers
The certificate includes the carried tape, input parsers, nested reply writers,
and the total malformed-transcript decoder. Intermediate packet widths are the
actual certified stage bounds. All polynomial constants precede the parameters. -/
namespace Foundations.FSPacketBudgets
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP MerkleBounds
open Cascade.PacketRoute Yao.PrepWriter ShamirRoot
theorem resumeCost (n : ℕ) : (FSHVZKResume.machine n).cost≤
    500000*((4*FSHVZKResume.width n+15921400)*((KM+6*3^42*65*241)*(100*(n+1))^2))*
      (KM*(100000*(n+1))^2) := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (FSTripleNormalize.cost n))
  · apply (cost_parseM_le _ (FSHVZKResume.shape ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    have w := (FSHVZKResume.writer (FSHVZKResume.width n)).count 0
    simp only [pow_zero,Nat.one_mul] at w
    simp only [FSHVZKResume.body,pcount,pcount_rdL,List.length_cons,List.length_nil]
    simp [FSHVZKResume.writer,test,tuple,field,slice,lit,cat,framed,FSHVZKResume.width] at w ⊢
    omega
private theorem forkHead (n : ℕ) : (FSForkController.head n).bound≤KM*(1000*(n+1))^2 := by
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have w := (FSForkController.headW n).count 0
  simp only [pow_zero,Nat.one_mul] at w
  simp [FSForkController.code,pcount,pcount_rdL]
  have wb : (FSForkController.headW n).bound≤150*(n+1) := by simp [FSForkController.headW,tuple,field,slice,lit,cat,framed];omega
  omega
private theorem forkEnd (n : ℕ) : (route n [1,2,3,4,5] (FSForkController.tailW n)).bound≤KM*(1000*(n+1))^2 := by
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [FSForkController.tailW,tuple,field,slice,lit,cat,framed];omega
structure Args where
  count : ℕ
  bits : ℕ
  width : ℕ
def size (a : Args) := a.count+a.bits+a.width
theorem forkCost : ∃ C d : ℕ,∀ (r ℓ n : ℕ), (FSForkController.machine r ℓ n).bound≤C*(r+ℓ+n+1)^d := by
  let P := Poly size
  have r : P Args.count := linear (fun a => by unfold size;omega)
  have l : P Args.bits := linear (fun a => by unfold size;omega)
  have n : P Args.width := linear (fun a => by unfold size;omega)
  have head := ((const KM).mul (((const 1000).mul (n.add (const 1))).pow 2)).of_le (fun a => forkHead a.width)
  have inner : P (fun a => (FSForkController.inner a.count a.bits).bound) :=
    (const KM).mul ((((const 100).mul (r.add (const 1))).mul (((r.add l).add (r.mul l)).add (const 1))).pow 2)
  have held := (((const 4).mul head).add (const 15921400)).mul inner
  have last := ((const KM).mul (((const 1000).mul (held.add (const 1))).pow 2)).of_le
    (fun a => forkEnd (first (FSForkController.head a.width).bound (FSForkController.inner a.count a.bits)).bound)
  have all := ((const 500000).mul head).mul (((const 500000).mul held).mul last)
  obtain ⟨C,d,H⟩ := all
  exact ⟨C,d,fun r ℓ n => H ⟨r,ℓ,n⟩⟩
end Foundations.FSPacketBudgets
