import Definitions.Def_Foundations_SigmaOrRawAnswer
import Definitions.Def_Foundations_SigmaOrRawOpenCost

namespace Foundations.SigmaOrRawAnswerCost
open SigabaNeo Cslib ShamirRoot MerkleBounds
open Yao.PrepWriter Cascade.PacketRoute
open SigmaOrRawClockRules
theorem update {I : Type} {z n t : I → ℕ} (a : Poly z n) (b : Poly z t) :
    Poly z (fun i => (IDSlotWrite.stage (n i) (t i)).bound) := by
  have pc : Poly z (fun i => (IDSlotWrite.code (n i) (t i)).pcount) :=
    ((b.add (MerkleBounds.const 1)).mul (((MerkleBounds.const 40).mul (a.add (MerkleBounds.const 1))).add (MerkleBounds.const 40))).of_le
      (fun i => IDSlotWrite.count _ _)
  simp only [IDSlotWrite.stage,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
theorem finish {I : Type} {z n t : I → ℕ} (a : Poly z n) (b : Poly z t) :
    Poly z (fun i => (SigmaOrRawAnswerGate.stage (n i) (t i)).bound) := by
  have w : ∀ N T,(SigmaOrRawAnswerGate.gate N T).bound≤300*(N+T+2) := by
    intro N T;cases T <;> simp [SigmaOrRawAnswerGate.gate,SigmaOrRawAnswerGate.accept,SigmaOrRawOpen.noReply,blank,
      tuple,framed,cat,lit,test,field,slice] <;> omega
  have wp : Poly z (fun i => (SigmaOrRawAnswerGate.gate (n i) (t i)).bound) :=
    ((MerkleBounds.const 300).mul ((a.add b).add (MerkleBounds.const 2))).of_le (fun i => w (n i) (t i))
  simp only [SigmaOrRawAnswerGate.stage,route,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
open SigmaOrRawIndex (Args)
private theorem indexCost : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawIndex.index i).bound) := by
  have b := SigmaOrRawIndex.bank.cost
  have t : Poly SigmaOrRawIndex.size Args.T := linear (by intro i;unfold SigmaOrRawIndex.size;omega)
  have cnt : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawCount.code (SigmaOrRawIndex.bank.gate i).bound i.T).pcount) :=
    ((MerkleBounds.const 1).add (t.mul (((MerkleBounds.const 10).mul (b.add (MerkleBounds.const 1))).add (MerkleBounds.const 10)))).of_le (fun _ => SigmaOrRawCount.count ..)
  have st : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawCount.stage (SigmaOrRawIndex.bank.gate i).bound i.T).bound) :=
    (MerkleBounds.const GGMHM.KM).mul (((b.add cnt).add (MerkleBounds.const 1)).pow 2)
  exact GQCost.sqStage (a:=SigmaOrRawIndex.bank.gate) (b:=fun i => SigmaOrRawCount.stage (SigmaOrRawIndex.bank.gate i).bound i.T) b st
theorem start : Poly SigmaOrRawIndex.size (fun i => (SigmaOrRawAnswer.before i).bound) := by
  let a := SigmaOrRawAnswerTerms.writeArgs.gate
  let c := fun i : Args => IDSlotWrite.stage (a i).bound i.T
  let u := SigmaOrRawAnswerTerms.update
  let p := SigmaOrRawAnswer.pre
  have n : Poly SigmaOrRawIndex.size Args.N := linear (by intro i;unfold SigmaOrRawIndex.size;omega)
  have t : Poly SigmaOrRawIndex.size Args.T := linear (by intro i;unfold SigmaOrRawIndex.size;omega)
  have wa := SigmaOrRawAnswerTerms.writeArgs.cost
  have uu := GQCost.sqStage (a:=a) (b:=c) wa (update (n:=fun i => (a i).bound) wa t)
  have inner := SigmaOrRawPairCost.pair (f:=SigmaOrRawIndex.index) (g:=u) n indexCost uu
  have pp := SigmaOrRawPairCost.pair (f:=SigmaOrRawAnswerTerms.saved.gate)
    (g:=fun i => IDHostPacket.pair i.N (SigmaOrRawIndex.index i) (u i)) n SigmaOrRawAnswerTerms.saved.cost inner
  let f := fun i : Args => SigmaOrRawAnswer.args.gate (p i).bound
  have ff := SigmaOrRawWireClock.eval (z:=SigmaOrRawIndex.size) SigmaOrRawAnswer.args (fun i => (p i).bound) pp
  exact GQCost.sqStage (a:=p) (b:=f) pp ff
open SigmaOrRawOpenCost (size)
abbrev Config := SigmaOrRawOpenCost.Args
theorem uniform : ∃ K d : ℕ,∀ i : Config,(SigmaOrRawAnswer.stage i.i i.M).M.cost≤K*(size i+1)^d := by
  have s : Poly size (fun i => SigmaOrRawIndex.size i.i) := linear (by intro i;unfold size;omega)
  have m : Poly size (fun i => i.M.cost) := linear (by intro i;unfold size;omega)
  have t : Poly size (fun i => i.i.T) := linear (by intro i;unfold size SigmaOrRawIndex.size;omega)
  let a := fun i : Config => SigmaOrRawAnswer.before i.i
  let b := fun i : Config => SigmaOrRawAnswer.call i.i i.M
  let f := fun i : Config => SigmaOrRawAnswer.fields.gate (b i).bound
  let e := fun i : Config => SigmaOrRawAnswerGate.stage (f i).bound i.i.T
  have aa := substitute (z:=size) (sz:=SigmaOrRawIndex.size) (fun j => (SigmaOrRawAnswer.before j).bound) SigmaOrRawOpenCost.Args.i start s
  have bb := invoke a SigmaOrRawOpenCost.Args.M aa m
  have ff := SigmaOrRawWireClock.eval (z:=size) SigmaOrRawAnswer.fields (fun i => (b i).bound) bb
  have ee := finish (n:=fun i => (f i).bound) (t:=fun i => i.i.T) ff t
  exact stageCost (fun i => seq (b i) (seq (f i) (e i))) (GQCost.sqStage (a:=b) (b:=fun i => seq (f i) (e i)) bb (GQCost.sqStage (a:=f) (b:=e) ff ee))
end Foundations.SigmaOrRawAnswerCost
