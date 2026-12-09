import Definitions.Def_Foundations_ThresholdSignatureParameters
import Definitions.Def_Foundations_ThresholdSignaturePortCost

/-! # One polynomial for the complete fixed-key signature machine -/
namespace Foundations.ThresholdSignatureBudget
open SigabaNeo Cslib Turing MRoutine EtMR CSM MerkleBounds GenericThresholdSig
open ThresholdSignatureParameters
open ThresholdSignaturePorts (Data)
open GenericThresholdSig.IndexScan (indices)
open ThresholdAuxiliaryKeys (Pair)
structure Instance where
  p : ThresholdSig.Params
  b : Signature.Params
  S : Impl Signature.sig
  A : Machine 2
  j : Fin p.n
  l : List ℕ
  r : List ℕ
  x : Pair
  order : indices p.n=l++(j.val+1)::r
  supp : x∈(ThresholdAuxiliaryKeys.sample (Signature.keyGen b S) j.val (p.n-j.val-1)).support

noncomputable def data (i : Instance) := make i.p i.b i.S i.A i.j i.l i.r i.x
def z (i : Instance) := SecurityTrace.simulationSize i.p i.b i.S+i.A.cost
abbrev P := Poly z
theorem ok (i : Instance) : (data i).Fits := fits _ _ _ _ _ _ _ _ i.order i.supp

private theorem aux_lengths (i : Instance) :
    (before i.x).length≤ i.p.n*(2*Signature.cost i.S+1) ∧ (afterKey i.x).length≤ i.p.n*(2*Signature.cost i.S+1) := by
  obtain ⟨a,b⟩ := (ThresholdAuxiliaryKeys.valid ..).mp i.supp
  have ha := iid_support _ _ _ a
  have hb := iid_support _ _ _ b
  have f (ks : List Key) (hl : ks.length≤ i.p.n) (hk : ∀ k ∈ ks,k∈(Signature.keyGen i.b i.S).support) :
      (encodeTuple (ks.map Prod.fst)).length≤ i.p.n*(2*Signature.cost i.S+1) := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simpa using hl)
    intro w hw
    obtain ⟨k,hm,rfl⟩ := List.mem_map.mp hw
    exact (key_width _ _ _ (hk _ hm)).1
  exact ⟨f _ (ha.1.trans_le i.j.isLt.le) ha.2,f _ (by rw [hb.1];omega) hb.2⟩

structure Bounds : Prop where
  a : P (fun i => i.A.cost)
  n : P (fun i => i.p.n)
  t : P (fun i => i.p.t)
  j : P (fun i => i.j.val+1)
  S : P (fun i => Signature.cost i.S)
  pw : P (fun i => (ThresholdSig.paramsWord i.p).length)
  V : P (fun i => hostCap i.b i.S)
  T : P (fun i => (data i).T)
  B : P (fun i => (data i).B)
  output : P (fun i => i.A.time)
  answer : P (fun i => (data i).answer)
  before : P (fun i => (data i).before.length)
  afterKey : P (fun i => (data i).afterKey.length)
  view : P (fun i => (data i).viewBound)
  skip : P (fun i => (data i).skip)

theorem bounds : Bounds := by
  have a : P (fun i => i.A.cost) := linear (fun i => by unfold z;omega)
  have n : P (fun i => i.p.n) := linear (fun i => by unfold z SecurityTrace.simulationSize;omega)
  have b : P (fun i => (Signature.paramsWord i.b).length) := linear (fun i => by unfold z SecurityTrace.simulationSize;omega)
  have pw : P (fun i => (ThresholdSig.paramsWord i.p).length) := linear (fun i => by unfold z SecurityTrace.simulationSize;omega)
  have s : P (fun i => Signature.cost i.S) := linear (fun i => by unfold z SecurityTrace.simulationSize;omega)
  have out := a.of_le (f:=fun i => i.A.time) (fun i => by unfold Machine.cost;omega)
  have v := (((const 2).mul b).add ((const 2).mul s)).add (const 2)
  have ans := (((const 2).mul (out.add (const 1))).add ((const 2).mul s)).add (const 2)
  have Tm : P (fun i => (data i).T) := ((const 4).mul (((((v.add ans).add pw).add a).add (const 39)).pow 7)).of_le
    (fun i => by
      have lim := ThresholdOracleDriver.cost_uniform i.A (ThresholdSig.paramsWord i.p) (hostCap i.b i.S) (answerCap i.S i.A)
      apply le_trans _ lim;change (ThresholdOracleDriver.driver i.A (ThresholdSig.paramsWord i.p) (hostCap i.b i.S) (answerCap i.S i.A)).time≤_;unfold Machine.cost;omega)
  have view := ((const 2).mul s).add (const 1)
  have pre :=  (n.mul view).of_le (fun i => (aux_lengths i).1)
  have suffix := (n.mul view).of_le (fun i => (aux_lengths i).2)
  have pub := (pre.add view).add suffix
  have full := (((((((const 2).mul pub).add ((const 2).mul Tm)).add (const 3)).add (n.mul view)).add v).add out).add s
  refine ⟨a,n,n.of_le (fun i => i.p.t_le),n.of_le (fun i => i.j.isLt),s,pw,v,Tm,full.add (const 2),out,ans,
    pre,suffix,view,?_⟩
  exact (((const 2).mul b).add (const 1)).of_le (fun i => by simp [data,make,Data.skip,MultiTapeTM.length_frame])

theorem machines : P (fun i => (data i).M.cost) ∧ P (fun i => (data i).N.cost) := by
  have hlen (i : Instance) : i.l.length+i.r.length≤ i.p.n := by
    have e := congrArg List.length i.order;simp [indices] at e;omega
  have aux := bounds.n.of_le (f:=fun i => (data i).aux.length) (by intro i;simpa [Data.aux,data,make] using hlen i)
  have sign := bounds.S.of_le (f:=fun i => (i.S.machine Signature.Alg.sign).cost) (by intro i;unfold Signature.cost Machine.cost;omega)
  refine ⟨ThresholdSigningPort.first_cost _ _ _ _ bounds.B aux sign (fun i => (ok i).jobs),?_⟩
  exact ThresholdBatchTransaction.finish_cost bounds.B (bounds.n.of_le (fun i => by have := hlen i;change i.l.length≤_;omega))

theorem control : P (fun i => (data i).control) := by
  let h := bounds
  have per := (((const 10).mul h.n).add ((const 2).mul h.B)).add (const 48)
  have setupCount := (((h.n.mul per).add ((const 60).mul ((h.B.add h.t).add (const 1)))).add (const 50)).of_le
    (f:=fun i => (data i).setupP.pcount) (fun i => by
      let D := data i
      have e := ThresholdSetupPort.count D.p.n (D.p.t-1) D.B (D.j+1) D.key
        (fun k hk => ((ok i).keys k hk).trans (ok i).signer)
      apply e.trans
      change _≤D.p.n*(10*D.p.n+2*D.B+48)+60*(D.B+D.p.t+1)+50
      gcongr;omega)
  have N := h.output.add (const 1)
  have row := h.t.mul (((((const 20).mul N).add ((const 4).mul h.n)).add ((const 4).mul h.S)).add (const 60))
  have count := (row.add ((const 100).mul (((N.add h.S).add h.j).add (const 1)))).add ((const 100).mul (N.add (const 1)))
  have finCount := count.of_le (f:=fun i => (data i).finishP.pcount) (fun _ => (ThresholdSignatureGate.bounds ..).2.2)
  have ini := (((((h.before.add h.afterKey).add h.skip).add ((const 2).mul h.view)).add (const 8)).add (const 2)).of_le
    (f:=fun i => (data i).initP.pcount) (fun _ => (ThresholdSessionInit.shape ..).2.2)
  have width := ((const (nn (NonceRouteWorkspace.carrier 0))).add
    ((const 4096).mul ((h.T.add ((const 6).mul h.B)).add (const 10)))).of_le
    (f:=fun i => nn (data i).C) (fun i => by rw [Data.C,NonceRouteWorkspace.width_eq])
  have space := ((((const 4).mul width).add (const 4)).add machines.1).add machines.2
  have exchange := ((h.T.add width).add space).add (const 1)
  exact ((((((h.T.add h.B).add h.output).add setupCount).add finCount).add ini).add exchange).add (const 10)

end Foundations.ThresholdSignatureBudget
