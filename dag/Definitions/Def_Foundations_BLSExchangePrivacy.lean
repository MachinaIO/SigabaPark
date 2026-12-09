import Definitions.Def_Foundations_BLSExchangeSimulation
import Definitions.Def_Foundations_QuadraticPairingCipher
/-! # Co-CDH escrow extraction at the group-element interface
The hash at the contract is a fresh uniform source point. The simulator
takes only the three public co-CDH elements; its output is the whole
public view, including Tracy's two public keys. -/
namespace Foundations.BLSExchangePrivacy
open Pairing BLSExchange BLSExchangeSimulation BLSAggregateWire QuadraticPairingCipher Cslib
variable (P : Certified.Params)
structure View where
  aliceKey : TwistPoint
  tracy1 : W
  tracy2 : TwistPoint
  hash : W
  v : W
  w : W
def honestView (a b t r : K P) : View :=
  ⟨BLSExchange.twist P a,group P t,BLSExchange.twist P t,group P b,(offer P t b a r).1,(offer P t b a r).2⟩
noncomputable def view (pk1 : W) (pk2 : TwistPoint) (hash : W) (d k : K P) : PMF View := do
  let tk ← linearCall P 1 pk1 (group P d)
  let (v,w) ← simulate P pk1 hash d k
  return ⟨pk2,tk,rightMix P d 1 pk2,hash,v,w⟩
theorem exactView (tw : TwistLaw P) (a b d k : K P) :
    view P (group P a) (BLSExchange.twist P a) (group P b) d k=PMF.pure (honestView P a b (a+d) (k-b)) := by
  have ht := tw d 1 a
  change rightMix P d 1 (BLSExchange.twist P a)=BLSExchange.twist P (d+1*a) at ht
  simp only [view,linearLaw,identical,bind,pure,PMF.pure_bind,ht,one_mul,add_comm d a,honestView]
noncomputable def solver (extract : View → PMF W) (pk1 : W) (pk2 : TwistPoint) (hash : W) : PMF W := do
  let masks ← Probability.PMF.uniformOfFintype (K P × K P)
  let v ← view P pk1 pk2 hash masks.1 masks.2
  extract v
theorem reduction (tw : TwistLaw P) (extract : View → PMF W) (a b : K P) :
    solver P extract (group P a) (BLSExchange.twist P a) (group P b) (group P (a*b)) =
      ((Probability.PMF.uniformOfFintype (K P × K P)).bind (fun tr =>
        extract (honestView P a b tr.1 tr.2))) (group P (a*b)) := by
  have eq : solver P extract (group P a) (BLSExchange.twist P a) (group P b) =
      (Probability.PMF.uniformOfFintype (K P × K P)).bind (fun tr =>
        extract (honestView P a b tr.1 tr.2)) := by
    unfold solver
    simp only [bind,exactView P tw,PMF.pure_bind]
    conv_rhs => rw [←distributed P a b,PMF.bind_map]
    rfl
  exact congrFun (congrArg DFunLike.coe eq) _
end Foundations.BLSExchangePrivacy
