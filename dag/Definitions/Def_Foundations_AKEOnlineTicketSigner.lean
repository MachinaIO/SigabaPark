import Definitions.Def_Foundations_AKEOnlineTickets
import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Cost
import Definitions.Def_Foundations_GQExtractCost

/-! Resume a selected-recipient encryption query on a physical tape. The
saved continuation carries the runtime MAC key, peer, nonces and host state. -/
namespace Foundations.AKEOnlineTicketSigner
open SigabaNeo Cslib AKEPartner AKEOnlineTickets ShamirRoot
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain GenericThresholdDec.Wires

def args (pw : W) (n : ℕ) := tuple [
  tuple [lit pw,field n 2,tuple [field n 3,field n 4,field n 5,field n 1]],field n 1,field n 6]
def pack (n : ℕ) := tuple [tuple [field n 2,field n 1],field n 3]
noncomputable def signer (g : Scheme) : Stage :=
  let m := decoded (g.M.machine MAC.Alg.sign)
  ⟨m,m.cost,le_rfl⟩
noncomputable def machine (g : Scheme) (n : ℕ) :=
  carry (route n [1,2,3,4,5,6] (args (MAC.paramsWord g.mac) n)) (fun _ => signer g)
    (fun k => route k [1,2,3] (pack k))

private theorem prepare (pw : W) (n : ℕ) (c auth peer rp rq st : W)
    (fit : (encodeTuple [c,auth,peer,rp,rq,st]).length≤n) :
    (route n [1,2,3,4,5,6] (args pw n)).M.run (encodeTuple [c,auth,peer,rp,rq,st])=
      PMF.pure (encodeTuple [encodeTuple [pw,auth,message peer rp rq c],c,st]) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl fit]
  have h (w : W) (hw : w∈[c,auth,peer,rp,rq,st]) := List.take_of_length_le ((field_len _ _ hw).trans fit)
  simp (config:={decide:=true}) [args,value_tuple,field,slice,lit,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,
    h c (by simp),h auth (by simp),h peer (by simp),h rp (by simp),h rq (by simp),h st (by simp),message]

private theorem finish (n : ℕ) (t c st : W) (fit : (encodeTuple [t,c,st]).length≤n) :
    (route n [1,2,3] (pack n)).M.run (encodeTuple [t,c,st])=PMF.pure (encodeTuple [encodeTuple [c,t],st]) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl fit]
  have h (w : W) (hw : w∈[t,c,st]) := List.take_of_length_le ((field_len _ _ hw).trans fit)
  simp (config:={decide:=true}) [pack,value_tuple,field,slice,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,
    h c (by simp),h t (by simp),h st (by simp)]

theorem run (g : Scheme) (n : ℕ) (c auth peer rp rq st : W)
    (fit : (encodeTuple [c,auth,peer,rp,rq,st]).length≤n) :
    (machine g n).M.run (encodeTuple [c,auth,peer,rp,rq,st])=
      (MAC.sign g.mac g.M auth (message peer rp rq c)).map (fun t => encodeTuple [encodeTuple [c,t],st]) := by
  rw [← PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ [c,st] (prepare _ _ _ _ _ _ _ _ fit) _ id
  · intro _
    change (decoded _).run _=_
    rw [decoded_run,PMF.map_id]
    unfold MAC.sign out1 Impl.run
    rw [PMF.map_comp]
    rfl
  · intro t _ h
    exact finish _ t c st h

open MerkleBounds

theorem cost_poly : ∃ K e : ℕ, ∀ (g : Scheme) (n : ℕ),
    (machine g n).M.cost ≤ K*(n+(MAC.paramsWord g.mac).length+(g.M.machine MAC.Alg.sign).cost+1)^e := by
  let z := fun i : Scheme × ℕ => i.2+(MAC.paramsWord i.1.mac).length+(i.1.M.machine MAC.Alg.sign).cost
  have hn : Poly z (fun i => i.2) := linear (by intro;dsimp [z];omega)
  have hw : Poly z (fun i => (MAC.paramsWord i.1.mac).length) := linear (by intro;dsimp [z];omega)
  have hm : Poly z (fun i => (i.1.M.machine MAC.Alg.sign).cost) := linear (by intro;dsimp [z];omega)
  let a := fun i : Scheme × ℕ => route i.2 [1,2,3,4,5,6] (args (MAC.paramsWord i.1.mac) i.2)
  have ha : Poly z (fun i => (a i).bound) := by
    simp only [a,route,args,tuple,framed,cat,lit,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have hs : Poly z (fun i => (signer i.1).bound) :=
    GenericThresholdDec.UniformCost.decoded hm
  let b := fun i : Scheme × ℕ => first (a i).bound (signer i.1)
  have hb : Poly z (fun i => (b i).bound) := GQExtractCost.carry ha hs
  have hc : Poly z (fun i => (route (b i).bound [1,2,3] (pack (b i).bound)).bound) := by
    simp only [route,pack,tuple,framed,cat,lit,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have total : Poly z (fun i => (machine i.1 i.2).bound) := GQCost.sqStage ha (GQCost.sqStage hb hc)
  obtain ⟨K,e,h⟩ := total
  exact ⟨K,e,fun g n => (machine g n).cost.trans (h (g,n))⟩

end Foundations.AKEOnlineTicketSigner
