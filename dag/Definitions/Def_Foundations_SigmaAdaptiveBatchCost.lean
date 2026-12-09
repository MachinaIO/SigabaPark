import Definitions.Def_Foundations_SigmaAdaptiveBatch
import Definitions.Def_Foundations_SigmaOrRawClockRules

namespace Foundations.SigmaAdaptiveBatchCost
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot Yao.PrepWriter Cascade.PacketRoute MerkleBounds
open SigmaAdaptiveBatch SigmaAdaptiveQueue
def X (g n h r B : ℕ) := g+n+h+r+B+1
theorem sel (off : ℕ) (yes : ℕ → Writer) (no : Writer) (ks : List ℕ) (g Z : ℕ)
    (hk : ∀ k∈ks,k≤g ∧ (yes k).bound≤Z) :
    (select off yes no ks).bound≤no.bound+ks.length*(off+g+5+Z) := by
  induction ks with
  | nil => simp [select]
  | cons k ks ih =>
    obtain ⟨kl,yl⟩ := hk k (by simp)
    have tail := ih (fun z hz => hk z (by simp [hz]))
    simp only [select,test,List.length_cons,Nat.succ_mul ks.length]
    omega
theorem gatherB (f : ℕ → Writer) (js : List ℕ) (Z : ℕ) (hk : ∀ j∈js,(f j).bound≤Z) :
    (gather f js).bound≤1+js.length*Z := by
  induction js with
  | nil => simp [gather,lit]
  | cons j js ih =>
    have top := hk j (by simp)
    have tail := ih (fun i hi => hk i (by simp [hi]))
    simp only [gather,cat,List.length_cons,Nat.succ_mul js.length]
    omega
def branch (g n h r B : ℕ) := 1024*(g+n+B*h+B*r+r+B+1)
theorem tr (g n h r B j : ℕ) (hj : j≤B) (f : Bool) :
    (track g n h r j f).bound≤branch g n h r B+(g+1)*(B*(g+1)+g+5+branch g n h r B) := by
  let Z := branch g n h r B
  let yes := fun k => if f then slice 4 j 1 else tuple [payload g n k (j*h),slice 5 (j*r) r]
  let no := if f then lit [false] else tuple [payload g n 0 0,slice 5 (j*r) r]
  have jh := Nat.mul_le_mul_right h hj
  have jr := Nat.mul_le_mul_right r hj
  have bh : no.bound≤Z := by
    cases f <;> simp [no,Z,branch,lit,payload,tuple,cat,framed,slice] <;> omega
  have yh (k : ℕ) (mem : k∈List.range (g+1)) : k≤g ∧ (yes k).bound≤Z := by
    have kg : k≤g := by simpa using mem
    have pad := Nat.sub_le (g+n) (k+j*h)
    refine ⟨kg,?_⟩
    cases f <;> simp [yes,Z,branch,lit,payload,tuple,cat,framed,slice] <;> omega
  have l := sel (j*(g+1)) yes no (List.range (g+1)) g Z yh
  simp only [List.length_range] at l
  apply l.trans
  gcongr
theorem budget (g n h r B : ℕ) :
    let a := branch g n h r B
    let b := a+(g+1)*(B*(g+1)+g+5+a)
    (writer g n h r B).bound≤4*(1+B*b)+3 := by
  intro a b
  have eff (flag : Bool) := gatherB (fun j => track g n h r j flag) (List.range B) b
    (fun j hj => tr g n h r B j (List.mem_range.mp hj).le flag)
  have t := eff true
  have f := eff false
  simp only [List.length_range] at t f
  simp only [writer,tuple,framed,cat,lit,List.length_nil]
  omega
structure Args where
  i : Config
  N : ℕ
  h : ℕ
def size (a : Args) := SigmaAdaptiveQueueCost.size a.i+a.N+a.h
theorem uniform : ∃ C d : ℕ,∀ a : Args,(machine a.i a.N a.h).cost≤C*(size a+1)^d := by
  have q : Poly size (fun a => SigmaAdaptiveQueueCost.size a.i) := linear (by intro a;unfold size;omega)
  have dq := SigmaOrRawClockRules.substitute (z:=size) (sz:=SigmaAdaptiveQueueCost.size)
    (fun i => (driver i).cost) Args.i SigmaAdaptiveQueueCost.uniform q
  have g : Poly size (fun a => a.i.g) := linear (by intro a;unfold size SigmaAdaptiveQueueCost.size;omega)
  have n : Poly size (fun a => a.i.n) := linear (by intro a;unfold size SigmaAdaptiveQueueCost.size;omega)
  have B : Poly size (fun a => a.i.B) := linear (by intro a;unfold size SigmaAdaptiveQueueCost.size;omega)
  have h : Poly size Args.h := linear (by intro a;unfold size;omega)
  have r : Poly size (fun a => a.i.record) := linear (by intro a;unfold size SigmaAdaptiveQueueCost.size;omega)
  have N : Poly size Args.N := linear (by intro a;unfold size;omega)
  have w : Poly size (fun a => (writer a.i.g a.i.n a.h a.i.record a.i.B).bound) := by
    apply Poly.of_le _ (fun a : Args => budget a.i.g a.i.n a.h a.i.record a.i.B)
    simp only [branch]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul
  let init := fun a : Args => initializer a.N a.i.g a.i.n a.h a.i.record a.i.B
  have gate : Poly size (fun a => (init a).bound) := by
    simp only [init,initializer,route,List.length_cons,List.length_nil]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  exact SigmaOrRawClockRules.chain (z:=size) (fun a => (init a).M) (fun a => driver a.i)
    (SigmaOrRawClockRules.stageCost (z:=size) init gate) dq
end Foundations.SigmaAdaptiveBatchCost
