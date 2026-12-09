import Definitions.Def_Foundations_SigmaOrRawInstall
import Definitions.Def_Foundations_SigmaOrClosedABICost

namespace Foundations.SigmaOrRawPlanted
open SigabaNeo Cslib MerkleBounds SigmaAndABI SigmaOrRawClockRules
structure Args where
  abi : SigmaAndClosedCost.Input
  request : List Bool
  bank : ℕ
  reply : ℕ
  A : Machine 5
def budget (i : Args) := 2*(i.bank+2+i.A.time)+2
def port (i : Args) : SigmaOrRawIndex.Args := ⟨budget i,i.A.time,i.request⟩
noncomputable def install (i : Args) : SigmaOrRawInstall.Config :=
  ⟨⟨port i,(SigmaOrClosedProver.commit i.abi.A i.abi.B i.abi.p i.abi.h).M⟩,
   ⟨port i,(SigmaOrClosedProver.respond i.abi.A i.abi.B i.abi.p i.abi.h).M⟩,i.bank,i.reply,i.A⟩
noncomputable def machine (i : Args) := SigmaOrRawInstall.compiled (install i)
def size (i : Args) := SigmaAndClosedCost.size i.abi+i.request.length+i.bank+i.reply+i.A.cost
theorem capacity (i : Args) (s : IDRelayTape.S) (q : List Bool) (hs : s.2.length ≤ i.bank+1)
    (hq : q.length ≤ i.A.time) : (encodeTuple [IDRelayTape.enc s,q]).length≤(port i).N := by
  simp only [port,budget,IDRelayTape.enc,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,
    List.length_append,Turing.MultiTapeTM.length_frame,List.length_cons,List.length_nil];omega
theorem uniform : ∃ K d : ℕ,∀ i : Args,(machine i).cost≤K*(size i+1)^d := by
  have a : Poly size (fun i => SigmaAndClosedCost.size i.abi) := linear (by intro i;unfold size;omega)
  have b : Poly size Args.bank := linear (by intro i;unfold size;omega)
  have r : Poly size Args.reply := linear (by intro i;unfold size;omega)
  have m : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have t : Poly size (fun i => i.A.time) := m.of_le (fun i => Nat.le_add_right i.A.time i.A.descLen)
  have q : Poly size (fun i => i.request.length) := linear (by intro i;unfold size;omega)
  have n : Poly size budget := ((MerkleBounds.const 2).mul ((b.add (MerkleBounds.const 2)).add t)).add (MerkleBounds.const 2)
  have p : Poly size (fun i => SigmaOrRawIndex.size (port i)) := (n.add t).add q
  have c := substitute (z:=size) (sz:=SigmaAndClosedCost.size)
    (fun j => (SigmaOrClosedProver.commit j.A j.B j.p j.h).M.cost) Args.abi SigmaOrClosedABICost.commitP a
  have e := substitute (z:=size) (sz:=SigmaAndClosedCost.size)
    (fun j => (SigmaOrClosedProver.respond j.A j.B j.p j.h).M.cost) Args.abi SigmaOrClosedABICost.responseP a
  have all : Poly size (fun i => SigmaOrRawInstall.size (install i)) :=
    ((((p.add c).add (p.add e)).add b).add r).add m
  exact substitute (z:=size) (sz:=SigmaOrRawInstall.size) (fun j => (SigmaOrRawInstall.compiled j).cost) install SigmaOrRawInstall.uniform all
end Foundations.SigmaOrRawPlanted
