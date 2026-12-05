import Definitions.Def_Foundations_Yao_AuthRedOrdinary

/-! Uniform polynomial cost of the ordinary authenticity channel, including its
guarded hybrid computation and the installation of the retained state. -/
namespace Foundations.Yao.AuthRedOrdinaryCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling GlueP GGMHM ElGamalM
open MerkleBounds AuthRedOrdinary PrepWriter

structure Args extends PrepCost.Args where
  M : Machine
  A : Machine 1

def size (a : Args) := PrepCost.size a.toArgs+a.M.cost+a.A.cost
abbrev P := Poly size

theorem cost : P (fun a => (machine a.p a.k a.κ a.ι a.j a.T a.M).cost) := by
  have hsecBits : P (fun a => a.p.secBits) := linear fun a => by unfold size PrepCost.size;omega
  have hinputs : P (fun a => a.p.inputs) := linear fun a => by unfold size PrepCost.size;omega
  have hgates : P (fun a => a.p.gates) := linear fun a => by unfold size PrepCost.size;omega
  have houtputs : P (fun a => a.p.outputs) := linear fun a => by unfold size PrepCost.size;omega
  have hk : P (fun a => a.k) := linear fun a => by unfold size PrepCost.size;omega
  have hκ : P (fun a => a.κ) := linear fun a => by unfold size PrepCost.size;omega
  have hι : P (fun a => a.ι) := linear fun a => by unfold size PrepCost.size;omega
  have hT : P (fun a => a.T) := linear fun a => by unfold size PrepCost.size;omega
  have hM : P (fun a => a.M.cost) := linear fun a => by unfold size PrepCost.size;omega
  have hA : P (fun a => a.A.cost) := linear fun a => by unfold size PrepCost.size;omega
  have hnW : P (fun a => nW a.p) := by unfold nW;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hcoin : P (fun a => coinCount a.p a.κ) := by unfold coinCount;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hcb : P (fun a => circuitBound a.p) := by unfold circuitBound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hn : P (fun a => OneShotSeed.count a.p a.κ) := by unfold OneShotSeed.count OneShotSeed.slots;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hext : P (fun a => extBound a.p a.T) := by unfold extBound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hN : P (fun a => AuthRedOrdinary.inputBound a.p a.κ a.T) := by unfold AuthRedOrdinary.inputBound AuthRedChannel.bound AuthRedState.bound HandlerSeed.L;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hc : P (fun a => carryBound a.p a.κ a.T) := by unfold carryBound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

  let t := fun a : Args => extBound a.p a.T
  let prep := fun a : Args => PrepMachine.machine a.p a.k a.κ a.ι a.j false (t a)
  have hprep : P (fun a => (prep a).cost) := by
    obtain ⟨K,d,h⟩ := PrepCost.cost
    apply Poly.of_le _ (fun a : Args => h {a.toArgs with T := t a, b := false})
    simp only [PrepCost.size,t]
    repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  let K := fun a : Args => kernel a.p a.k a.κ a.ι a.j a.T a.M
  have hK : P (fun a => (K a).cost) := by
    obtain ⟨L,d,h⟩ := HybridReduction.cost_kernel
    let clk := fun a : Args => {a.A with time := t a}
    have hd : P (fun a => a.A.descLen) := hA.of_le (fun a => by unfold Machine.cost;omega)
    apply Poly.of_le _ (fun a : Args => h ⟨a.p,a.k,a.κ,a.ι,prep a,a.M,clk a⟩)
    simp only [HybridReduction.size]
    change P (fun a => L*(a.p.secBits+a.p.inputs+a.p.gates+a.p.outputs+a.k+a.κ+a.ι+
      (prep a).cost+a.M.cost+(extBound a.p a.T+a.A.descLen)+1)^d)
    repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  let n := fun a : Args => AuthRedOrdinary.inputBound a.p a.κ a.T
  let c := fun a : Args => carryBound a.p a.κ a.T
  let d := fun a : Args => (K a).time+c a
  change P n at hN
  change P c at hc
  have ht : P (fun a => (K a).time) := hK.of_le (fun a => (K a).time_le_cost)
  have hd : P d := ht.add hc
  have hstart : P (fun a => (start a.p a.κ (n a)).cost) := by
    have hw : P (fun a => pcount ((layout a.p a.κ (n a)).code 0)) := by
      apply Poly.of_le _ (fun a : Args => (layout a.p a.κ (n a)).count 0)
      simp only [layout,tuple,cat,framed,field,slice,lit,AuthRedQuery.dummy,
        Turing.MultiTapeTM.length_frame,List.length_replicate,List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
    apply Poly.of_le _ (fun a : Args => cost_parseCM_le [1,2] (OneShotSeed.count a.p a.κ)
      (open_cert a.p a.κ (n a)).1 (n a+1) (4*n a+2))
    simp only [openP,pcount,pcount_rdN,List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hcarry : P (fun a => (Carry.onFirst (K a) (c a)).cost) := by
    apply Poly.of_le _ (fun a : Args => Carry.cost_onFirst_le (K a) (c a))
    unfold Carry.onFirstFactor;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have hstop : P (fun a => (stop (d a)).cost) := by
    have hw (i j : Fin 40) : P (fun a => pcount ((finishW (d a) i j).code 0)) := by
      apply Poly.of_le _ (fun a : Args => (finishW (d a) i j).count 0)
      simp only [finishW,tuple,cat,framed,field,slice,lit,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
    have h₁ := hw 4 3
    have h₂ := hw 6 6
    have h₃ := hw 6 2
    apply Poly.of_le _ (fun a : Args => cost_parseM_le [1,2,3] (close_cert (d a)).1 (d a+1) (6*d a+3))
    simp only [closeP,select,pcount,pcount_rdL,List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)
  have comp {f g : Args → Machine} (hf : P (fun a => (f a).cost)) (hg : P (fun a => (g a).cost)) :
      P (fun a => ((f a).andThenLin (g a)).cost) :=
    (((MerkleBounds.const 500000).mul hf).mul hg).of_le (fun a => Machine.cost_andThenLin_le_mul ..)
  exact comp hstart (comp hcarry hstop)

end Foundations.Yao.AuthRedOrdinaryCost
