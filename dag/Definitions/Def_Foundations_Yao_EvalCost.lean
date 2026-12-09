import Definitions.Def_Foundations_Yao_EvalMachine
import Definitions.Def_Foundations_Yao_AssemblyCost

/-! Uniform polynomial complexity of the full evaluator, including both loops,
the bounded frame programs, circuit loader and output selector. -/

set_option maxHeartbeats 4000000
namespace Foundations.Yao.EvalCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling HashSignU

structure Args where
  p : Params
  k : ℕ
  κ : ℕ
  ι : ℕ
  M : Machine

def size (a : Args) := a.p.secBits+a.p.inputs+a.p.gates+a.p.outputs+a.k+a.κ+a.ι+1

def Z (a : Args) := size a * a.M.cost

theorem size_le (a : Args) : size a ≤ Z a := Nat.le_mul_of_pos_right _ a.M.one_le_cost
theorem one_size (a : Args) : 1 ≤ size a := by simp [size]

/-- All inputs share the coefficient and exponent. -/
def Poly (f : Args → ℕ) := ∃ C e : ℕ, ∀ a, f a ≤ C*(Z a)^e

theorem constP (c : ℕ) : Poly (fun _ => c) := ⟨c,0,fun _ => pc _⟩
theorem varP {f : Args → ℕ} (h : ∀ a, f a ≤ Z a) : Poly f :=
  ⟨1,1,fun a => (h a).trans pv⟩

theorem addP {f g : Args → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a+g a) := by
  obtain ⟨K,e,hK⟩ := hf
  obtain ⟨L,d,hL⟩ := hg
  exact ⟨K+L,e+d,fun a => pb_add ((one_size a).trans (size_le a)) (hK a) (hL a)⟩

theorem mulP {f g : Args → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a*g a) := by
  obtain ⟨K,e,hK⟩ := hf
  obtain ⟨L,d,hL⟩ := hg
  exact ⟨K*L,e+d,fun a => pb_mul (hK a) (hL a)⟩

theorem powP {f : Args → ℕ} (n : ℕ) (hf : Poly f) : Poly (fun a => (f a)^n) := by
  obtain ⟨K,e,hK⟩ := hf
  exact ⟨K^n,e*n,fun a => pb_pow n (hK a)⟩

theorem below {f g : Args → ℕ} (h : ∀ a, f a ≤ g a) (hg : Poly g) : Poly f := by
  obtain ⟨K,e,hK⟩ := hg
  exact ⟨K,e,fun a => (h a).trans (hK a)⟩

theorem maxP {f g : Args → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun a => max (f a) (g a)) :=
  below (fun a => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) (addP hf hg)

theorem compP {M N : Args → Machine} (hm : Poly (fun a => (M a).cost))
    (hn : Poly (fun a => (N a).cost)) : Poly (fun a => ((M a).andThenLin (N a)).cost) :=
  below (fun a => Machine.cost_andThenLin_le_mul (M a) (N a)) (mulP (mulP (constP _) hm) hn)

theorem loopP {M R Q : Args → Machine} {N K : Args → ℕ}
    (hm : Poly (fun a => (M a).cost)) (hr : Poly (fun a => (R a).cost))
    (hq : Poly (fun a => (Q a).cost)) (hn : Poly N) (hk : Poly K) :
    Poly (fun a => (MLoop.loopMachine (M a) (R a) (Q a) (N a) (K a)).cost) := by
  apply below (fun a => (MLoop.cost_loopMachine_le_pow (M a) (R a) (Q a) (N a) (K a)).trans
    (Nat.mul_le_mul_right _ (GGMHM.loopC_le ..)))
  exact mulP (mulP (constP _) (powP 8 (addP (addP (addP (addP hn hk) hr) hq) (constP 1)))) (powP 6 hm)

structure BaseBounds : Prop where
  s : Poly (fun a => a.p.secBits)
  i : Poly (fun a => a.p.inputs)
  g : Poly (fun a => a.p.gates)
  o : Poly (fun a => a.p.outputs)
  k : Poly (fun a => a.k)
  κ : Poly (fun a => a.κ)
  ι : Poly (fun a => a.ι)
  M : Poly (fun a => a.M.cost)
  w : Poly (fun a => nW a.p)
  n : Poly (fun a => a.κ+1)
  pW : Poly (fun a => (paramsWord a.p).length)
  pw : Poly (fun a => (EvalMachine.pw a.k a.κ a.ι).length)
  cb : Poly (fun a => circuitBound a.p)
  pb : Poly (fun a => GarblePack.packBound a.p a.κ)
  b : Poly (fun a => EvalMachine.fieldBound a.p a.k a.κ a.ι)
  r : Poly (fun a => (RowMachine.machine a.M a.k a.κ a.ι).cost)

theorem baseBounds : BaseBounds := by
  have s : Poly (fun a => a.p.secBits) := varP fun a => (show _ ≤ size a by unfold size;omega).trans (size_le a)
  have i : Poly (fun a => a.p.inputs) := varP fun a => (show _ ≤ size a by unfold size;omega).trans (size_le a)
  have g : Poly (fun a => a.p.gates) := varP fun a => (show _ ≤ size a by unfold size;omega).trans (size_le a)
  have o : Poly (fun a => a.p.outputs) := varP fun a => (show _ ≤ size a by unfold size;omega).trans (size_le a)
  have k : Poly (fun a => a.k) := varP fun a => (show _ ≤ size a by unfold size;omega).trans (size_le a)
  have κ : Poly (fun a => a.κ) := varP fun a => (show _ ≤ size a by unfold size;omega).trans (size_le a)
  have ι : Poly (fun a => a.ι) := varP fun a => (show _ ≤ size a by unfold size;omega).trans (size_le a)
  have M : Poly (fun a => a.M.cost) := varP fun a => Nat.le_mul_of_pos_left _ (one_size a)
  have w : Poly (fun a => nW a.p) := addP (addP i (constP 1)) g
  have n : Poly (fun a => a.κ+1) := addP κ (constP 1)
  have pW : Poly (fun a => (paramsWord a.p).length) := by
    simp only [paramsWord,PRFMAC.length_four,unary,List.length_replicate]
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply addP | with_reducible apply mulP )
  have pw : Poly (fun a => (EvalMachine.pw a.k a.κ a.ι).length) := by
    simp only [EvalMachine.pw,PRF.paramsWord,PRFMAC.length_four,prfParams,unary,List.length_replicate]
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply addP | with_reducible apply mulP )
  have cb : Poly (fun a => circuitBound a.p) := by
    unfold circuitBound
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply addP | with_reducible apply mulP )
  have pb : Poly (fun a => GarblePack.packBound a.p a.κ) := by
    dsimp only [GarblePack.packBound,Select.pairLen]
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply addP | with_reducible apply mulP )
  let B := fun a : Args => EvalMachine.fieldBound a.p a.k a.κ a.ι
  have b : Poly B := by
    dsimp only [B,EvalMachine.fieldBound]
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply addP | with_reducible apply mulP )
  have c : Poly (fun a => MaskLoop.callBound a.k a.κ a.ι) := by
    dsimp only [MaskLoop.callBound]
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply maxP | with_reducible apply addP | with_reducible apply mulP )
  have r : Poly (fun a => (RowMachine.machine a.M a.k a.κ a.ι).cost) := by
    apply below (fun a => MaskLoop.cost_machine_le a.M (RowMachine.finish (a.κ+1)) _ 2)
    have h := fun a : Args => RowMachine.cost_finish (a.κ+1)
    have hf : Poly (fun a => (RowMachine.finish (a.κ+1)).cost) := by
      apply below h
      repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply powP | with_reducible apply addP | with_reducible apply mulP )
    unfold MaskLoop.rotateClock Prog.unfrT MLoop.appTime
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply powP | with_reducible apply addP | with_reducible apply mulP )
  exact ⟨s,i,g,o,k,κ,ι,M,w,n,pW,pw,cb,pb,b,r⟩

theorem evaluator : Poly (fun a => (EvalMachine.machine a.p a.k a.κ a.ι a.M).cost) := by
  obtain ⟨s,i,g,o,k,κ,ι,M,w,n,pW,pw,cb,pb,b,r⟩ := baseBounds
  let B := fun a : Args => EvalMachine.fieldBound a.p a.k a.κ a.ι
  change Poly B at b
  have req : Poly (fun a => (EvalRequest.machine (a.κ+1) (B a)).cost) := by
    apply below (fun a => EvalRequest.cost_machine (a.κ+1) (B a))
    simp only [EvalRequest.count_core]
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply powP | with_reducible apply addP | with_reducible apply mulP )
  have dr : Poly (fun a => (EvalDriver.machine (a.κ+1) (nW a.p) (B a)).cost) := by
    apply below (fun a => EvalDriver.cost_machine (a.κ+1) (nW a.p) (B a))
    simp only [EvalDriver.count_core,GateRoute.count_gate]
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply powP | with_reducible apply addP | with_reducible apply mulP )
  have out : Poly (fun a => (OutputRoute.machine (a.κ+1) (nW a.p) a.p.outputs).cost) := by
    apply below (fun a => OutputRoute.cost_machine (a.κ+1) (nW a.p) a.p.outputs)
    unfold OutputRoute.bound
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply powP | with_reducible apply addP | with_reducible apply mulP )
  have load : Poly (fun a => (EvalInit.machine (EvalMachine.pw a.k a.κ a.ι) a.ι a.p.gates (B a)).cost) := by
    apply below (fun a => EvalInit.cost_machine (EvalMachine.pw a.k a.κ a.ι) a.ι a.p.gates (B a))
    simp only [EvalInit.count_core]
    repeat' (first | with_reducible assumption | with_reducible exact constP _ | with_reducible apply powP | with_reducible apply addP | with_reducible apply mulP )
  exact compP load (compP dr (loopP (compP req r) dr out (below (fun _ => MLoop.time_le_cost _) dr) g))

theorem uniform : ∃ C e : ℕ, ∀ (p : Params) (k κ ι : ℕ) (prf : Impl PRF.sig),
    (EvalMachine.machine p k κ ι (prf.machine PRF.Alg.eval)).cost ≤
      C*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1)^e*(PRF.cost prf)^e := by
  obtain ⟨C,e,h⟩ := evaluator
  refine ⟨C,e,?_⟩
  intro p k κ ι prf
  simpa only [Z,size,Nat.mul_pow,Nat.mul_assoc,PRF.cost,Machine.cost] using
    h (Args.mk p k κ ι (prf.machine PRF.Alg.eval))

end Foundations.Yao.EvalCost
