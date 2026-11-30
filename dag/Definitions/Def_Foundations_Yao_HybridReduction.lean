import Definitions.Def_Foundations_Yao_HybridBatchCost
import Definitions.Def_Foundations_Yao_KernelGuard
import Definitions.Def_Foundations_Yao_HandlerCost

/-! The remaining constructor contract concerns only a successful query's
row queue. Circuit validation, consumed requests, sampling, the hybrid batch,
state installation, the interactive oracle and adversary inlining are compiled. -/
namespace Foundations.Yao.HybridReduction
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling GlueP GGMHM

def Prepares (P : Machine) (p : Params) (k κ ι j : ℕ) (F : List Bool → List Bool → List Bool)
    (b : Bool) (T : ℕ) : Prop :=
  ∀ q bank seed f x, q.length ≤ T → bank.length+1 ≤ HandlerSeed.L κ p.gates →
    HandlerSeed.Cached ι p.gates κ bank → seed.length = OneShotSeed.count p κ → OneShotParse.parse p b q = some (f,x) →
    P.run (KernelGuard.orig q false bank seed) = PMF.pure
      (HybridBatch.queue (HybridBatch.seedEnv p ι κ F j f x bank seed) k f)

noncomputable def successM (P M : Machine) (p : Params) (k κ ι : ℕ) :=
  P.andThenLin (HybridBatch.machine p k κ ι (HybridBatch.fieldBound p k κ ι) M)

theorem success {P : Machine} {p : Params} {k κ ι j T : ℕ} {F : List Bool → List Bool → List Bool}
    {G : Impl PRF.sig} (hc : PRFComputes (prfParams k κ ι) G F) {b : Bool}
    (hp : Prepares P p k κ ι j F b T) : KernelGuard.Success (successM P (G.machine PRF.Alg.eval) p k κ ι)
      p ι κ F j b T := by
  intro q bank seed f x hq hb hbank hs h
  rw [successM,Machine.run_andThenLin,hp q bank seed f x hq hb hbank hs h,PMF.pure_bind]
  exact HybridBatch.result_of_queue hc j b q bank seed f x h

noncomputable def kernel (P M : Machine) (p : Params) (k κ ι T : ℕ) :=
  KernelGuard.machine p κ T (successM P M p k κ ι)

theorem realizes {P : Machine} {p : Params} {k κ ι j T : ℕ} {F : List Bool → List Bool → List Bool}
    {G : Impl PRF.sig} (hc : PRFComputes (prfParams k κ ι) G F) {b : Bool}
    (hp : Prepares P p k κ ι j F b T) :
    HandlerSeed.KernelRuns (kernel P (G.machine PRF.Alg.eval) p k κ ι T) p ι κ F j b T :=
  KernelGuard.realizes (success hc hp)

open MerkleBounds

structure Args where
  p : Params
  k : ℕ
  κ : ℕ
  ι : ℕ
  P : Machine
  M : Machine
  A : Machine 1

def size (x : Args) := x.p.secBits+x.p.inputs+x.p.gates+x.p.outputs+x.k+x.κ+x.ι+x.P.cost+x.M.cost+x.A.cost
abbrev PolyP := Poly size
private theorem comp {M N : Args → Machine} (hm : PolyP (fun x => (M x).cost)) (hn : PolyP (fun x => (N x).cost)) :
    PolyP (fun x => ((M x).andThenLin (N x)).cost) :=
  (((MerkleBounds.const 500000).mul hm).mul hn).of_le (fun x => Machine.cost_andThenLin_le_mul ..)
local macro "cert" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible exact MerkleBounds.const _
    | with_reducible apply Poly.pow
    | with_reducible apply Poly.add
    | with_reducible apply Poly.mul)

theorem cost_kernel : PolyP (fun x => (kernel x.P x.M x.p x.k x.κ x.ι x.A.time).cost) := by
  have ss : PolyP (fun x => x.p.secBits) := linear fun x => by unfold size; omega
  have i : PolyP (fun x => x.p.inputs) := linear fun x => by unfold size; omega
  have g : PolyP (fun x => x.p.gates) := linear fun x => by unfold size; omega
  have o : PolyP (fun x => x.p.outputs) := linear fun x => by unfold size; omega
  have k : PolyP (fun x => x.k) := linear fun x => by unfold size; omega
  have κ : PolyP (fun x => x.κ) := linear fun x => by unfold size; omega
  have ι : PolyP (fun x => x.ι) := linear fun x => by unfold size; omega
  have P : PolyP (fun x => x.P.cost) := linear fun x => by unfold size; omega
  have M : PolyP (fun x => x.M.cost) := linear fun x => by unfold size; omega
  have A : PolyP (fun x => x.A.cost) := linear fun x => by unfold size; omega
  have w : PolyP (fun x => nW x.p) := by unfold nW;cert
  have t : PolyP (fun x => x.A.time) := A.of_le (fun x => by unfold Machine.cost; omega)
  have N : PolyP (fun x => KernelGuard.bound x.p x.κ x.A.time) := by
    unfold KernelGuard.bound HandlerSeed.L OneShotSeed.count coinCount OneShotSeed.slots;cert
  let S := fun x : Args => successM x.P x.M x.p x.k x.κ x.ι
  have hs : PolyP (fun x => (S x).cost) := by
    apply comp P
    obtain ⟨C,d,h⟩ := HybridBatchCost.bounded
    apply Poly.of_le _ (fun x : Args => h ⟨x.p,x.k,x.κ,x.ι,x.M⟩)
    simp only [EvalCost.Z,EvalCost.size];cert
  have st : PolyP (fun x => (S x).time) := hs.of_le (fun x => (S x).time_le_cost)
  let n := fun x : Args => KernelGuard.bound x.p x.κ x.A.time
  change PolyP n at N
  have start : PolyP (fun x => (KernelGuard.start (n x)).cost) := by
    apply Poly.of_le _ (fun x : Args => cost_parseM_le KernelGuard.triple (KernelGuard.setup_cert (n x)).1 (n x+1) (n x))
    simp only [KernelGuard.setup,KernelGuard.triple,pcount,pcount_frmL,List.length_cons,List.length_nil];cert
  have cap : PolyP (fun x => nW x.p-1) := w.of_le (fun _ => Nat.sub_le ..)
  have chk : PolyP (fun x => (QueryGuardMachine.machine x.p x.A.time).cost) := by
    apply Poly.of_le _ (fun x : Args => QueryGuardMachine.cost_machine x.p x.A.time)
    unfold QueryGuardMachine.work QueryGuardMachine.iCount;cert
  have left : PolyP (fun x => (Carry.onFirst (QueryGuardMachine.machine x.p x.A.time) (4*n x+5)).cost) := by
    apply Poly.of_le _ (fun x : Args => Carry.cost_onFirst_le (QueryGuardMachine.machine x.p x.A.time) (4*n x+5))
    unfold Carry.onFirstFactor;cert
  have mid : PolyP (fun x => (KernelGuard.swap (n x)).cost) := by
    apply Poly.of_le _ (fun x : Args => cost_parseM_le KernelGuard.triple (lf_frmL (41 : Fin 42) (n x) [2,1,3])
      (n x+1) (2*n x+7))
    simp only [KernelGuard.triple,pcount_frmL,List.length_cons,List.length_nil];cert
  have right : PolyP (fun x => (Carry.onFirst (S x) (2*n x+7)).cost) := by
    apply Poly.of_le _ (fun x : Args => Carry.cost_onFirst_le (S x) (2*n x+7))
    unfold Carry.onFirstFactor;cert
  have last : PolyP (fun x => (KernelGuard.stop (S x).time).cost) := by
    apply Poly.of_le _ (fun x : Args => cost_parseM_le KernelGuard.triple KernelGuard.close_cert.1
      ((S x).time+2) (2*(S x).time+7))
    simp only [KernelGuard.triple,List.length_cons,List.length_nil];cert
  exact comp start (comp left (comp mid (comp right last)))

theorem uniform : ∃ C d : ℕ, 1 ≤ d ∧ ∀ (p : Params) (k κ ι : ℕ) (G : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool), PRFComputes (prfParams k κ ι) G F →
    ∀ (A : Machine 1) (j : Fin (nW p)) (b : Bool) (P : Machine), Prepares P p k κ ι j F b A.time →
      ∃ R : Machine 1, ReductionLaw p ι κ F k A R j b ∧
        R.cost ≤ C*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+P.cost+PRF.cost G+A.cost+1)^d := by
  obtain ⟨C,d,hd,hh⟩ := HandlerCost.reduction_of_kernel
  obtain ⟨K,e,hK⟩ := cost_kernel
  have h (x : Args) : x.p.secBits+x.p.inputs+x.p.gates+x.p.outputs+x.ι+x.κ+
      (kernel x.P x.M x.p x.k x.κ x.ι x.A.time).cost+x.A.cost+1 ≤ (K+1)*(size x+1)^(e+1) := by
    have h0 := hK x
    have h1 : (size x+1)^e ≤ (size x+1)^(e+1) := by gcongr <;> omega
    have h2 : size x+1 ≤ (size x+1)^(e+1) := Nat.le_pow (by omega)
    have h3 : x.p.secBits+x.p.inputs+x.p.gates+x.p.outputs+x.ι+x.κ+x.A.cost+1 ≤ size x+1 := by unfold size;omega
    rw [Nat.add_mul,Nat.one_mul]
    have h4 := Nat.mul_le_mul_left K h1
    change (kernel x.P x.M x.p x.k x.κ x.ι x.A.time).cost ≤ K*(size x+1)^e at h0
    omega
  refine ⟨C*(K+1)^d,(e+1)*d,Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),?_⟩
  intro p k κ ι G F hc A j b P hp
  let x : Args := ⟨p,k,κ,ι,P,G.machine PRF.Alg.eval,A⟩
  obtain ⟨R,hr,hn⟩ := hh p k ι κ F A j b _ (realizes hc hp)
  refine ⟨R,hr,hn.trans ?_⟩
  have hl := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (h x) d)
  simpa only [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc,x,size,PRF.cost,Machine.cost] using hl

/-- A uniform polynomial queue compiler suffices for the original multiplicative
reduction-cost statement, without any gate-identifier or PRF-output-length hypothesis. -/
theorem uniform_of_prepares (K r : ℕ) (prep : ∀ (p : Params) (k κ ι : ℕ) (G : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool), PRFComputes (prfParams k κ ι) G F →
    ∀ (A : Machine 1) (j : Fin (nW p)) (b : Bool), ∃ P : Machine, Prepares P p k κ ι j F b A.time ∧
      P.cost ≤ K*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1)^r*(PRF.cost G)^r*A.cost^r) :
    ∃ C e : ℕ, 1 ≤ e ∧ ∀ (p : Params) (k κ ι : ℕ) (G : Impl PRF.sig)
      (F : List Bool → List Bool → List Bool), PRFComputes (prfParams k κ ι) G F →
      ∀ (A : Machine 1) (j : Fin (nW p)) (b : Bool), ∃ R : Machine 1, ReductionLaw p ι κ F k A R j b ∧
        R.cost ≤ C*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1)^e*(PRF.cost G)^e*A.cost^e := by
  obtain ⟨C,d,hd,h⟩ := uniform
  refine ⟨C*(K+3)^d,(r+1)*d,Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),?_⟩
  intro p k κ ι G F hc A j b
  obtain ⟨P,hp,hK⟩ := prep p k κ ι G F hc A j b
  obtain ⟨R,hr,hcR⟩ := h p k κ ι G F hc A j b P hp
  let n := p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1
  let z := n*PRF.cost G*A.cost
  have hn : 1 ≤ n := by unfold n;omega
  have ha := Machine.one_le_cost A
  have hg : 1 ≤ PRF.cost G := Machine.one_le_cost (G.machine PRF.Alg.eval)
  have h₁ : n ≤ z := (Nat.le_mul_of_pos_right _ hg).trans (Nat.le_mul_of_pos_right _ ha)
  have h₂ : PRF.cost G ≤ z := (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_mul_of_pos_right _ ha)
  have h₃ : A.cost ≤ z := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hg)
  have hz := hn.trans h₁
  have h₄ : z ≤ z^(r+1) := Nat.le_pow (by omega)
  have h₅ : z^r ≤ z^(r+1) := by gcongr <;> omega
  have h₆ : P.cost ≤ K*z^r := by simpa only [z,n,Nat.mul_pow,Nat.mul_assoc] using hK
  have h₇ := Nat.mul_le_mul_left K h₅
  have he : n+P.cost+PRF.cost G+A.cost ≤ (K+3)*z^(r+1) := by rw [Nat.add_mul];omega
  have hb : R.cost ≤ C*(n+P.cost+PRF.cost G+A.cost)^d := by
    convert hcR using 2 <;> unfold n <;> ring
  refine ⟨R,hr,hb.trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left he d)).trans ?_)⟩
  simp only [Nat.mul_pow,← Nat.pow_mul,z,n]
  apply le_of_eq;ring

end Foundations.Yao.HybridReduction
