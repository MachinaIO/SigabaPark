import Definitions.Def_Foundations_GQSigmaStat
import Definitions.Def_Foundations_GQIDStageCost
/-! # Uniform cost of the native five-machine RSA Sigma protocol
All public scalar lengths, the actual parameter-header length and the sampler
precision are charged. The same polynomial works for every RSA group. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace Foundations.GQSigmaCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo MerkleBounds GQSigmaTape GQTape
open RSAHashStages RSAHashWires ShamirRoot GQIDAlgorithms GQIDStageCost GQCost
abbrev A := GQIDStageCost.Args
def sz (i : A) := GQIDStageCost.size i+i.e.size
abbrev P := Poly sz
abbrev w (i : A) := i.k+1
private theorem coords : P GQIDStageCost.Args.P ∧ P GQIDStageCost.Args.k ∧ P w ∧ P GQIDStageCost.Args.h ∧ P GQIDStageCost.Args.s ∧ P (fun i => i.e.size) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals apply linear;intro i;simp only [sz,GQIDStageCost.size,w];omega
private theorem smaller {f : A → ℕ} (q : GQIDStageCost.B f) : P f := by
  obtain ⟨C,d,b⟩ := q
  exact ⟨C,d,fun i => (b i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold sz;omega) d))⟩
private theorem stageSeq {F G : A → Stage} (f : P (fun i => (F i).M.cost)) (g : P (fun i => (G i).M.cost)) :
    P (fun i => (seq (F i) (G i)).M.cost) :=
  (((MerkleBounds.const 500000).mul f).mul g).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
private theorem routeCost (ks : A → List ℕ) (arg : A → Expr) (n : P (fun i => bytes (ks i)))
    (q : P (fun i => width (bytes (ks i)) (ks i) (arg i))) : P (fun i => (route (ks i) (arg i)).M.cost) :=
  (rt ks arg n q).of_le (fun i => Stage.cost _)
private theorem tails : P (fun i => (GQTape.commit i.k (w i) i.s).M.cost) ∧
    P (fun i => (GQTape.simulate i.k (w i) i.h i.s).M.cost) := by
  obtain ⟨p,k,W,h,s,e⟩ := coords
  obtain ⟨C,d,q⟩ := GQCost.uniform
  have full := (MerkleBounds.const C).mul (((((k.add W).add h).add s).add (MerkleBounds.const 1)).pow d)
  have left (a b c d : ℕ) : a≤a+b+c+d := by omega
  have right (a b c d : ℕ) : d≤a+b+c+d := by omega
  constructor
  · exact full.of_le fun i => (left _ _ _ _).trans (q ⟨i.k,w i,i.h,i.s⟩)
  · exact full.of_le fun i => (right _ _ _ _).trans (q ⟨i.k,w i,i.h,i.s⟩)
theorem algs : P (fun i => (generate i.P i.k i.n i.e i.s [w i,w i]).M.cost) ∧
    P (fun i => (response i.P (w i) i.h i.n).M.cost) ∧
    P (fun i => (simulator i.P i.k i.h i.n i.e i.s).M.cost) := by
  obtain ⟨p,k,W,h,s,e⟩ := coords
  refine ⟨stageSeq (routeCost _ _ ?_ ?_) tails.1,
    stageSeq (routeCost _ _ ?_ ?_) ((smaller GQIDStageCost.honestStages.2.2).of_le (fun i => Stage.cost _)),
    stageSeq (routeCost _ _ ?_ ?_) tails.2⟩
  all_goals simp only [width,bytes,tuple,GQSigmaTape.respArg,GQSigmaTape.simArg,verArg,extArg,List.length_replicate,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem extractCost : P (fun i => (extractor i.P (w i) i.h i.n i.e).M.cost) := by
  obtain ⟨p,k,W,h,s,e⟩ := coords
  obtain ⟨C,d,q⟩ := GQExtractCost.uniform
  have E : P (fun i => (GQExtract.extractor (w i) i.h i.e).M.cost) :=
    ((MerkleBounds.const C).mul ((((W.add h).add e).add (MerkleBounds.const 1)).pow d)).of_le (fun i => q ..)
  have bw : P (fun i => width (w i) [] (tuple [.input])) := by
    simp only [width,tuple];with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have box : P (fun i => (routeN (w i) [] (tuple [.input])).M.cost) := (wire W bw).of_le (fun _ => Stage.cost _)
  exact stageSeq (routeCost _ _ (by simp only [width,bytes,tuple,GQSigmaTape.respArg,GQSigmaTape.simArg,verArg,extArg,List.length_replicate,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow) (by simp only [width,bytes,tuple,GQSigmaTape.respArg,GQSigmaTape.simArg,verArg,extArg,List.length_replicate,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)) (stageSeq E box)
private theorem layoutLength (ks : List ℕ) : (GQIDVerifier.layout ks).length=bytes ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change ((LamportCanonU.framePat (List.replicate k none))++GQIDVerifier.layout ks).length=_
    rw [List.length_append,LamportCanonU.frame_length,List.length_replicate,ih];simp [bytes];omega
theorem verifyCost : P (fun i => (verifier i.P (w i) i.h i.n i.e).cost) := by
  obtain ⟨p,k,W,h,s,e⟩ := coords
  let ks (i : A) := [i.P,w i,w i,i.h,w i]
  have size : P (fun i => bytes (ks i)) := by
    unfold ks; simp only [width,bytes,tuple,GQSigmaTape.respArg,GQSigmaTape.simArg,verArg,extArg,List.length_replicate,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  obtain ⟨C,d,v⟩ := SigmaPacket.uniform
  have badSize (i : A) : (encodeTuple (bad i.P (w i) i.h)).length=bytes (ks i) := by simp [bad,enc_len,ks]
  have pat : P (fun i => (SigmaPacket.machine (GQIDVerifier.layout (ks i)) (encodeTuple (bad i.P (w i) i.h))).cost) :=
    ((MerkleBounds.const C).mul (((size.add size).add (MerkleBounds.const 1)).pow d)).of_le
      (fun i => by simpa only [badSize,layoutLength] using v (GQIDVerifier.layout (ks i)) (encodeTuple (bad i.P (w i) i.h)))
  have sub := W.of_le (f:=fun i => w i-i.h) (fun _ => Nat.sub_le ..)
  have r : P (fun i => (route (ks i) (verArg (w i) i.h)).M.cost) := by
    apply routeCost _ _ size
    unfold ks;simp only [width,bytes,tuple,GQSigmaTape.respArg,GQSigmaTape.simArg,verArg,extArg,List.length_replicate,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  obtain ⟨K,j,b⟩ := GQCheckedCost.uniform
  have V := ((MerkleBounds.const K).mul ((W.add (MerkleBounds.const 1)).pow j)).of_le
    (f:=fun i => (GQChecked.validator (w i) i.n i.e).cost) (fun i => b ..)
  have inner := (((MerkleBounds.const 500000).mul r).mul V).of_le
    (f:=fun i => ((route (ks i) (verArg (w i) i.h)).M.andThenLin (GQChecked.validator (w i) i.n i.e)).cost)
    (fun _ => Machine.cost_andThenLin_le_mul ..)
  exact (((MerkleBounds.const 500000).mul pat).mul inner).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
private theorem sumF (J : Impl SigmaProtocol.sig) : SigmaProtocol.cost J =
    (J.machine 0).cost+(J.machine 1).cost+(J.machine 2).cost+(J.machine 3).cost+(J.machine 4).cost :=
  Fin.sum_univ_five (fun j => (J.machine j).cost)
private theorem matrixCost (a b c d e : Machine) (J : Impl SigmaProtocol.sig)
    (h : J.machine=![a,b,fixed c,fixed d,e]) :
    SigmaProtocol.cost J=a.cost+b.cost+c.cost+d.cost+e.cost := by
  rw [sumF,h]
  simp only [Matrix.cons_val,Fin.isValue,fixed_cost]
theorem uniform : ∃ C d : ℕ,∀ i : A,
    SigmaProtocol.cost (implementation i.P i.k i.h i.n i.e i.s)≤C*(sz i+1)^d := by
  obtain ⟨c,r,s⟩ := algs
  obtain ⟨K,j,b⟩ := ((((c.add r).add verifyCost).add extractCost).add s)
  refine ⟨K,j,fun i => ?_⟩
  rw [matrixCost _ _ _ _ _ _ rfl]
  exact b i
end Foundations.GQSigmaCost
