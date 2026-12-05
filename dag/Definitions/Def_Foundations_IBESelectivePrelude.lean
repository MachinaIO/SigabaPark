import Definitions.Def_Foundations_ROMStatefulDriver
import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_ElGamal_Reduction
import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_IBEClockedTape
/-! # Registering the guessed digest before starting the adaptive IBE client
The prelude makes the actual selective registration call, stores its private
initial table, and starts the client with the public parameters and returned
master key. The other three port programs are supplied separately. -/
namespace Foundations.IBESelectivePrelude
open SigabaNeo Cslib ROM ROMStatefulDriver Cascade.PacketRoute Yao.PrepWriter
def room (L : ℕ) := 2*L+4
noncomputable def before (d : ROM.Word) := route 2 [1,2] (lit (encodeTuple [d,[]]))
noncomputable def after (p : IBE.Params) (st : ROM.Word) (L : ℕ) :=
  route (room L) [1] (tuple [tuple [lit (IBE.paramsWord p),field (room L) 1],lit st])
noncomputable def plan (p : IBE.Params) (st d : ROM.Word) (L : ℕ) (F : Plan 3 3) : Plan 4 3 :=
  Fin.lastCases (exchange IBE.selSelectOp (before d).M (after p st L).M) F
theorem prepare (d : ROM.Word) : OPRFOneMorePairResult.effect (before d).M (encodeTuple [[],[]])=PMF.pure (d,[]) := by
  unfold OPRFOneMorePairResult.effect before
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl (by decide)]
  simp [lit,OPRFOneMorePairResult.reads]
theorem reply (p : IBE.Params) (st k : ROM.Word) (L : ℕ) (hk : k.length≤L) :
    OPRFOneMorePairResult.effect (after p st L).M (Turing.MultiTapeTM.frame (k.take L)++[]) =
    PMF.pure (encodeTuple [IBE.paramsWord p,k],st) := by
  rw [List.take_of_length_le hk]
  change ((after p st L).M.run (encodeTuple [k])).map _=_
  rw [after,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl
    (by simp [GGM.length_encodeTuple',room];omega)]
  have cap : k.length≤room L := by unfold room;omega
  simp [value_tuple,lit,field,slice,env,port,GlueP.ld,GlueP.updApp,List.take_of_length_le cap,OPRFOneMorePairResult.reads]
def selected (d : ROM.Word) (keys : ROM.Word × ROM.Word) : IBE.SelState :=
  {target := some d,mpk := keys.1,msk := keys.2,challenged := false}
theorem keyWidth (p : IBE.Params) (impl : SigabaNeo.Impl IBE.sig) (v : ROM.Word × ROM.Word) (hv : v∈(IBE.setup p impl).support) :
    v.1.length≤(impl.machine IBE.Alg.setup).time := by
  obtain ⟨out,hm,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  exact ElGamalR.length_out1_le impl IBE.Alg.setup _ _ _ ((PMF.mem_support_map_iff ..).mpr ⟨out,hm,rfl⟩)
theorem register_law (p : IBE.Params) (impl : SigabaNeo.Impl IBE.sig) (b : Bool) (st d : ROM.Word) (L : ℕ)
    (F : Plan 3 3) (valid : IBE.IsId p d) (fits : ∀ k∈(IBE.setup p impl).support,k.1.length≤L) :
    host (plan p st d L F) L (IBE.selOracle p impl b) (Fin.last 3,[]) ([],{}) =
      (IBE.setup p impl).map fun k => (encodeTuple [IBE.paramsWord p,k.1],st,selected d k) := by
  simp only [host,plan,Fin.lastCases_last,exchange,prepare,PMF.pure_bind,IBE.selOracle,ite_true,valid]
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  simp only [Function.comp_apply,reply p st k.1 L (fits k hk),PMF.pure_map]
  rfl
noncomputable def reducer (p : IBE.Params) (st d : ROM.Word) (L : ℕ) (F : Plan 3 3) (A : Machine 3) :=
  ROMStatefulDriver.machine (plan p st d L F) (QFetchU.machine [] (2*((IBE.paramsWord p).length+L)+2) A) L []
theorem launch (p : IBE.Params) (impl : SigabaNeo.Impl IBE.sig) (b : Bool) (st d : ROM.Word) (L : ℕ)
    (F : Plan 3 3) (A : Machine 3) (valid : IBE.IsId p d) (fits : ∀ k∈(IBE.setup p impl).support,k.1.length≤L) :
    IBE.selExp p impl b (reducer p st d L F A) =
      ((IBE.setup p impl).bind fun k =>
        A.runWith (host F L (IBE.selOracle p impl b)) (encodeTuple [IBE.paramsWord p,k.1]) (st,selected d k)).map
        (fun r => (r.1,r.2.2)) := by
  rw [IBE.selExp,reducer,ROMStatefulDriver.run,QFetchU.machine_law]
  · rw [register_law p impl b st d L F valid fits,PMF.bind_map]
    have restricted : (fun q : Fin 3 × ROM.Word => host (plan p st d L F) L (IBE.selOracle p impl b) (q.1.castSucc,q.2)) =
        host F L (IBE.selOracle p impl b) := by
      funext q u
      simp only [host,plan,Fin.lastCases_castSucc]
    rw [restricted]
    rfl
  · rw [register_law p impl b st d L F valid fits]
    intro r hr
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    have h := fits k hk
    simp [PRFMAC.length_two];omega
end Foundations.IBESelectivePrelude
