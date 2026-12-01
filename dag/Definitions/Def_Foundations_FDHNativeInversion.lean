import Definitions.Def_Foundations_FDHPortInstall
import Definitions.Def_Foundations_FDHTDFGameBridge

/-! # The native inverter in the actual TDP one-wayness experiment -/
namespace Foundations.FDHNativeInversion
open SigabaNeo Cslib ROM FDHRuntimeDriver FDHDynamicSlot FDHCacheCapacity
structure Config where
  h : ROM.Params
  p : Signature.Params
  tp : TDF.Params
  t : SigabaNeo.Impl TDF.sig
  A : Machine 2
  j : Fin (A.time+1)
def N (a : Config) := a.A.time+1
def U (a : Config) := 2*((Signature.paramsWord a.p).length+(a.t.machine TDF.Alg.keyGen).time)+2
def S (a : Config) := FDHPortSpace.cap a.h (N a) a.j (U a)
noncomputable def bound (a : Config) := 2*((QFetchU.machine [] (U a) a.A).time+S a)+2
noncomputable def localArgs (a : Config) (op : Fin 2) : FDHCompiledCache.Args :=
  ⟨a.h,a.p,a.tp,N a,bound a,decide (op=1),a.t.machine TDF.Alg.eval⟩
noncomputable def ports (a : Config) (j : Fin 3) : Machine :=
  Fin.lastCases (FDHRuntimeWires.fetch (bound a)) (fun i => FDHBoundedPort.machine (localArgs a i)) j
noncomputable def limit (a : Config) := ∑ j,(ports a j).time
def installBound (a : Config) := 2*((TDF.paramsWord a.tp).length+(a.t.machine TDF.Alg.keyGen).time+a.h.outLen)+3
noncomputable def init (a : Config) :=
  FDHPortInstall.machine (Signature.paramsWord a.p) a.j (N a) (installBound a)
noncomputable def machine (a : Config) :=
  FDHRuntimeInverter.machine (init a) (ports a) a.A (U a) (S a) (limit a)
theorem pkSize (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (k : Word × Word) (hk : k∈(TDF.keyGen tp t).support) :
    k.1.length≤(t.machine TDF.Alg.keyGen).time := by
  unfold TDF.keyGen out2 SigabaNeo.Impl.run at hk
  rw [PMF.map_comp,PMF.mem_support_map_iff] at hk
  obtain ⟨z,hz,rfl⟩ := hk
  exact (SchnorrID.length_getD_decodeTuple_le ..).trans (ElGamalM.length_le_time_of_mem _ _ _ hz)
theorem run (a : Config) (k : Word × Word) (hk : k∈(TDF.keyGen a.tp a.t).support) (y : Word)
    (img : y.length≤a.h.outLen) (f : Word → Word)
    (eval : ∀ x,x.length=a.h.outLen → TDF.eval a.tp a.t k.1 x=PMF.pure (f x)) :
    (machine a).run (encodeTuple [TDF.paramsWord a.tp,k.1,y]) =
    (a.A.runWith (FDHDynamicSlot.host a.h (FDHNativeSigningJournal.allowed a.p) f y)
      (encodeTuple [Signature.paramsWord a.p,k.1]) (.waiting a.j,empty)).map
      (fun r => FDHDynamicExtraction.candidate r.1) := by
  let src := encodeTuple [Signature.paramsWord a.p,k.1]
  let enc := FDHCacheController.record src y (N a)
  let good := FDHPortSpace.Good a.h (N a) a.j
  let O := capped a.h (FDHNativeSigningJournal.allowed a.p) f y (N a)
  let T := (QFetchU.machine [] (U a) a.A).time
  have pk := pkSize a.tp a.t k hk
  have u : src.length≤U a := by simp [src,U,PRFMAC.length_two];omega
  have size (s : Store) (ok : good s) : (enc s).length≤S a := FDHPortSpace.size _ _ _ _ s ok src y u img
  have evalRaw : ∀ x : Word,x.length=a.h.outLen →
      ((a.t.machine TDF.Alg.eval).run (encodeTuple [TDF.paramsWord a.tp,k.1,x])).map StreamCipher.dec1=PMF.pure (f x) := by
    intro x hx
    simpa only [TDF.eval,Glue.out1_eq_map _ _ (by decide : (TDF.sig TDF.Alg.eval).outputs.length=1)] using eval x hx
  have handlers (j : Fin 3) (q : Word) (s : Store) (hq : q.length≤T) (ok : good s) :
      (ports a j).run (encodeTuple [q,enc s]) =
      (joint O (fun _ => src) (j,q) s).map (fun r => encodeTuple [r.1,enc r.2]) := by
    have fit : (encodeTuple [q,enc s]).length≤bound a := by
      have hs := size s ok
      simp only [PRFMAC.length_two,bound];change 2*q.length+2*(enc s).length+2≤2*(T+S a)+2;omega
    revert j
    apply Fin.lastCases
    · simp only [ports,Fin.lastCases_last,joint,PMF.pure_map]
      exact FDHRuntimeWires.fetchRun _ q src _ fit
    · intro op
      simp only [ports,Fin.lastCases_castSucc,joint]
      exact FDHBoundedPort.run (localArgs a op) (op,q) s k.1 y f ok.1 rfl evalRaw fit
  have prev (j : Fin 3) (q : Word) (s : Store) (hq : q.length≤T) (ok : good s)
      (r : Word × Store) (hr : r∈(joint O (fun _ => src) (j,q) s).support) : good r.2 ∧ r.1.length≤limit a := by
    have bound' : (encodeTuple [r.1,enc r.2]).length≤(ports a j).time := ElGamalM.length_le_time_of_mem _ _ _ (by
      rw [handlers j q s hq ok];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩)
    refine ⟨?_,((Cascade.PacketRoute.field_len _ _ (List.mem_cons_self ..)).trans bound').trans (Finset.single_le_sum (fun i _ => Nat.zero_le ((ports a i).time)) (Finset.mem_univ j))⟩
    revert hr
    refine Fin.lastCases ?_ (fun op => ?_) j
    · intro hr
      change r∈(PMF.pure (src,s)).support at hr
      rw [PMF.mem_support_pure_iff] at hr;exact hr ▸ ok
    · intro hr
      apply FDHPortSpace.survives _ _ _ _ _ _ (op,q) s ok r
      simpa [joint] using hr
  have initLaw := FDHPortInstall.run (Signature.paramsWord a.p) (TDF.paramsWord a.tp) k.1 y a.j (N a) (installBound a)
    (by simp [installBound,PRFMAC.length_three];omega)
  have execute := FDHRuntimeInverter.run (init a) (ports a) a.A (U a) (S a) (limit a) O
    (fun _ => src) enc good (.waiting a.j,empty) _ initLaw (FDHPortSpace.first ..) size u handlers prev
  exact execute.trans (congrArg (PMF.map (fun r => FDHDynamicExtraction.candidate r.1)) (FDHCacheCapacity.execution ..))
end Foundations.FDHNativeInversion
