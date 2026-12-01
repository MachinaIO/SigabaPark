import Definitions.Def_Foundations_SigmaOrRawGuard

namespace Foundations.SigmaOrRawGuardedInstall
open SigabaNeo Cslib ShamirRoot MerkleBounds IDHostCircuit SigmaActiveFiveGame
open SigmaOrRawPlanted (Args size port)
open SigmaOrRawClockRules
abbrev Word := List Bool
noncomputable def raw (a : Args) := (SigmaOrClosedProver.respond a.abi.A a.abi.B a.abi.p a.abi.h).M
noncomputable def norm (a : Args) := SigmaOrRawGuard.stage (SigmaOrRawAnswer.before (port a)).bound a.abi.h (raw a)
noncomputable def config (a : Args) : SigmaOrRawInstall.Config :=
  {SigmaOrRawPlanted.install a with answer := ⟨port a,(norm a).M⟩}
noncomputable def machine (a : Args) := SigmaOrRawInstall.compiled (config a)
theorem uniform : ∃ K d : ℕ,∀ a : Args,(machine a).cost≤K*(size a+1)^d := by
  have z : Poly size (fun i => SigmaAndClosedCost.size i.abi) := linear (by intro i;unfold size;omega)
  have b : Poly size Args.bank := linear (by intro i;unfold size;omega)
  have r : Poly size Args.reply := linear (by intro i;unfold size;omega)
  have m : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have t : Poly size (fun i => i.A.time) := m.of_le (fun i => Nat.le_add_right i.A.time i.A.descLen)
  have q : Poly size (fun i => i.request.length) := linear (by intro i;unfold size;omega)
  have n : Poly size SigmaOrRawPlanted.budget := ((MerkleBounds.const 2).mul ((b.add (MerkleBounds.const 2)).add t)).add (MerkleBounds.const 2)
  have p : Poly size (fun i => SigmaOrRawIndex.size (port i)) := (n.add t).add q
  have h : Poly size (fun i => i.abi.h) := linear (by intro i;unfold size SigmaAndClosedCost.size;omega)
  have c := substitute (z:=size) (sz:=SigmaAndClosedCost.size)
    (fun j => (SigmaOrClosedProver.commit j.A j.B j.p j.h).M.cost) Args.abi SigmaOrClosedABICost.commitP z
  have e := substitute (z:=size) (sz:=SigmaAndClosedCost.size)
    (fun j => (SigmaOrClosedProver.respond j.A j.B j.p j.h).M.cost) Args.abi SigmaOrClosedABICost.responseP z
  have fit := substitute (z:=size) (sz:=SigmaOrRawIndex.size) (fun i => (SigmaOrRawAnswer.before i).bound)
    port SigmaOrRawAnswerCost.start p
  have wrapped := stageCost (z:=size) norm (SigmaOrRawGuard.price (z:=size) raw fit h e)
  have all : Poly size (fun i => SigmaOrRawInstall.size (config i)) :=
    ((((p.add c).add (p.add wrapped)).add b).add r).add m
  exact substitute (z:=size) (sz:=SigmaOrRawInstall.size) (fun j => (SigmaOrRawInstall.compiled j).cost) config SigmaOrRawInstall.uniform all
end Foundations.SigmaOrRawGuardedInstall
