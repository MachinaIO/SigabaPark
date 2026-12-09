import Definitions.Def_Foundations_ThresholdCCAParameters
import Definitions.Def_Foundations_ThresholdCCAControlCost
import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Uniform

/-! # Polynomial capacities and tape machine costs for each supported CCA embedding -/
namespace Foundations.ThresholdCCABudget
open SigabaNeo Cslib Turing EtMR MerkleBounds GenericThresholdDecC ThresholdCCAParameters
open ThresholdCCAPorts (Data)
open GenericThresholdSig (Key iid_support)

def z (i : Instance) := Hybrid.simulationSize i.p i.b i.S i.E i.k+i.A.cost
abbrev P := Poly z
structure Bounds : Prop where
  a : P (fun i => i.A.cost)
  n : P (fun i => i.p.n)
  k : P (fun i => i.k)
  e : P (fun i => PKE.cost i.E)
  sh : P (fun i => (i.S.machine SecretSharing.Alg.share).cost)
  pw : P (fun i => (ThresholdDec.paramsWord i.p).length)
  bp : P (fun i => (PKE.paramsWord i.b).length)
  sp : P (fun i => (SecretSharing.paramsWord GenericThresholdDec.words (GenericThresholdDec.sp i.p)).length)
  canonical : P (fun i => PKE.cost (base i.b i.E))
  decM : P (fun i => ((implementation i.p i.b i.S i.E).machine ThresholdDec.Alg.dec).cost)
  V : P Instance.hostCap
  T : P (fun i => i.data.T)
  B : P (fun i => i.data.B)
  pre : P (fun i => i.data.before.length)
  post : P (fun i => i.data.afterKey.length)
  K : P (fun i => i.data.K)

private theorem key_lengths (i : Instance) : i.data.before.length ≤ i.p.n*(2*PKE.cost i.E+1) ∧
    i.data.afterKey.length ≤ i.p.n*(2*PKE.cost i.E+1) := by
  obtain ⟨a,b⟩ := (ThresholdAuxiliaryKeys.valid ..).mp i.supp
  have ha := iid_support _ _ _ a
  have hb := iid_support _ _ _ b
  have f (ks : List Key) (hl : ks.length ≤ i.p.n) (hk : ∀ k∈ks,k∈(PKE.keyGen i.b i.E).support) :
      (encodeTuple (ks.map Prod.fst)).length ≤ i.p.n*(2*PKE.cost i.E+1) := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simpa using hl)
    intro w hw
    obtain ⟨k,hm,rfl⟩ := List.mem_map.mp hw
    exact (GenericThresholdDec.Bounds.keys_le _ _ (hk _ hm)).1
  exact ⟨f _ (ha.1.trans_le i.j.isLt.le) ha.2,f _ (by rw [hb.1];omega) hb.2⟩

private theorem a : P (fun i => i.A.cost) := linear (by intro;unfold z;omega)
private theorem n : P (fun i => i.p.n) := linear (by intro;unfold z Hybrid.simulationSize GenericThresholdDec.Bounds.size;omega)
private theorem k : P (fun i => i.k) := linear (by intro;unfold z Hybrid.simulationSize;omega)
private theorem e : P (fun i => PKE.cost i.E) := linear (by intro;unfold z Hybrid.simulationSize GenericThresholdDec.Bounds.size;omega)
private theorem sh : P (fun i => (i.S.machine SecretSharing.Alg.share).cost) := linear (by intro;unfold z Hybrid.simulationSize GenericThresholdDec.Bounds.size Machine.cost SecretSharing.cost;omega)
private theorem pw : P (fun i => (ThresholdDec.paramsWord i.p).length) := linear (by intro;unfold z Hybrid.simulationSize GenericThresholdDec.Bounds.size;omega)
private theorem bp : P (fun i => (PKE.paramsWord i.b).length) := linear (by intro;unfold z Hybrid.simulationSize GenericThresholdDec.Bounds.size;omega)
private theorem sp : P (fun i => (SecretSharing.paramsWord GenericThresholdDec.words (GenericThresholdDec.sp i.p)).length) := (((const 4).mul n).add (const 3)).of_le (fun i => GenericThresholdDec.Bounds.sp_len i.p)
private theorem size : P (fun i => GenericThresholdDec.Bounds.size i.p i.b i.S i.E) := linear (by intro;unfold z Hybrid.simulationSize;omega)

private theorem canon : P (fun i => PKE.cost (base i.b i.E)) := by
  obtain ⟨c,d,h⟩ := base_cost
  refine ⟨c,d,?_⟩
  intro i
  have hi := h (⟨i.p,i.b,i.S,i.E⟩ : GenericThresholdDec.UniformCost.Inputs)
  exact hi.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by
    dsimp only [GenericThresholdDec.UniformCost.scale,z,Hybrid.simulationSize,GenericThresholdDec.Bounds.size];omega) d))

private theorem dec_le (p : ThresholdDec.Params) (I : Impl ThresholdDec.sig) :
    (I.machine ThresholdDec.Alg.dec).cost ≤ ThresholdDec.cost p I := by
  have mult := Nat.mul_le_mul_right (I.machine ThresholdDec.Alg.dec).time p.t_pos
  unfold ThresholdDec.cost Machine.cost;simp only [Nat.one_mul] at mult;omega

private theorem decM : P (fun i => ((implementation i.p i.b i.S i.E).machine ThresholdDec.Alg.dec).cost) := by
  obtain ⟨c,d,h⟩ := implementation_cost
  refine ⟨c,d,?_⟩
  intro i
  exact ((dec_le i.p (implementation i.p i.b i.S i.E)).trans (h i.p i.b i.S i.E)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by unfold z Hybrid.simulationSize;omega) d))
private theorem K : P (fun i => i.data.K) := a.of_le (f:=fun i => i.data.K) (fun i => by change i.A.time ≤ i.A.cost;unfold Machine.cost;omega)
private theorem V : P Instance.hostCap := (((const 2).mul bp).add ((const 2).mul e)).add (const 2)
private theorem T : P (fun i => i.data.T) := ((const 4).mul (((((V.add (const 1)).add pw).add a).add (const 39)).pow 7)).of_le (by
    intro i;refine le_trans ?_ (ThresholdOracleDriver.cost_uniform i.A (ThresholdDec.paramsWord i.p) i.hostCap 1)
    change (ThresholdOracleDriver.driver i.A (ThresholdDec.paramsWord i.p) i.hostCap 1).time ≤ _;unfold Machine.cost;omega)
private theorem pre : P (fun i => i.data.before.length) := (n.mul (((const 2).mul e).add (const 1))).of_le (fun i => (key_lengths i).1)
private theorem post : P (fun i => i.data.afterKey.length) := (n.mul (((const 2).mul e).add (const 1))).of_le (fun i => (key_lengths i).2)

private theorem time_poly (F : Instance → Machine) (h : P (fun i => (F i).cost)) : P (fun i => (F i).time) :=
  h.of_le (fun i => MLoop.time_le_cost (F i))

set_option maxHeartbeats 700000 in
theorem bounds : Bounds := by
  have pub := (pre.add (((const 2).mul T).add (const 1))).add post
  have hist := K.mul (((const 2).mul (((const 2).mul T).add (const 6))).add (const 1))
  have st := ((((const 2).mul pub).add ((const 2).mul T)).add (const 3)).add hist
  have w := ThresholdCCAChallengeWidth.polynomial n k e bp pub T T st
  have dt := time_poly (fun i => (implementation i.p i.b i.S i.E).machine ThresholdDec.Alg.dec) decM
  have op := n.mul (((const 2).mul dt).add (const 1))
  have key := (((const 2).mul n).add ((const 2).mul e)).add (const 2)
  have B := ((((((((const 2).add T).add st).add w).add op).add sp).add (e.add (const 1))).add
    (n.mul (((const 2).mul key).add (const 1)))).add ((((const 2).mul pw).add ((const 2).mul key)).add (const 2))
  exact ⟨a,n,k,e,sh,pw,bp,sp,canon,decM,V,T,B,pre,post,K⟩

theorem machines : P (fun i => i.data.M.cost) ∧ P (fun i => i.data.N.cost) ∧
    P (fun i => i.data.U.cost) ∧ P (fun i => i.data.V.cost) := by
  let h := bounds
  have j := h.n.of_le (fun i => i.j.isLt.le)
  have aux := h.n.of_le (f:=fun i => i.data.aux.length) (by
    intro i;have eqn := congrArg List.length i.order
    simp only [List.length_finRange,List.length_append,List.length_cons] at eqn
    unfold Data.aux;rw [List.length_map,List.length_append]
    change i.l.length+i.r.length ≤ i.p.n;omega)
  exact ⟨ThresholdCCAChallengePort.first_cost _ _ _ _ _ _ _ _ h.B h.k h.n h.bp h.sp h.sh h.e,
    ThresholdCCAResume.cost h.B j,ThresholdCCAOpenPrepare.cost _ _ _ _ _ _ _ h.B h.n aux h.decM
      (fun i => (i.data.open_fit i.fits).2),ThresholdCCAOpenResume.cost h.B j⟩

end Foundations.ThresholdCCABudget
