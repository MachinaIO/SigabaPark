import Definitions.Def_Foundations_OkamotoClockedCost
import Definitions.Def_Foundations_OkamotoPublicCheck

/-! Boneh–Shoup, Theorem 19.23. From the external base and sampled key,
expose the base and public representation to the source. Carry both private
coordinates across its execution on the protected continuation tape. -/
namespace Foundations.OkamotoPublicRouting
open SigabaNeo SigabaNeo.Tape.Prog Cslib DLog OkamotoClockedInverter SigmaShares
open ShamirRoot GQTape RSAHashWires RSAHashStages OkamotoCollisionTape
def layout (P : ZpParams) := tuple [tuple [.reg 1,firstField 0 P.width],secondField 0 P.width (pairLen P)]
noncomputable def splitKey (P : ZpParams) := route [keyLen P,P.width] (layout P)
def pub (H Y : List Bool) := encodeTuple [H,Y]
theorem split_run (P : ZpParams) (H Y secret : List Bool)
    (hh : H.length=P.width) (hy : Y.length=P.width) (hs : secret.length=pairLen P) :
    (splitKey P).M.run (input P H (encodeTuple [Y,secret]))=PMF.pure (encodeTuple [pub H Y,secret]) := by
  let ws := [encodeTuple [Y,secret],H]
  have sizes : ws.map List.length=[keyLen P,P.width] := by
    simp [ws,keyLen,limbs2,encodeTuple_cons,encodeTuple_nil,hh,hy,hs];omega
  apply (route_run _ (layout P) ws sizes).trans
  apply congrArg PMF.pure
  have f := firstField_eval ws 0 Y secret rfl
  have s := secondField_eval ws 0 Y secret rfl
  rw [hy] at f
  rw [hy,hs] at s
  simp only [layout,eval_tuple,List.map_cons,List.map_nil,f,s,pub];rfl
def bound (P : ZpParams) := limbs2 (limbs2 P.width P.width) (pairLen P)
noncomputable def call (P : ZpParams) (A : Machine) := seq (splitKey P) (first (bound P) (SigmaParallel.stage A))
theorem private_call (P : ZpParams) (A : Machine) (H Y secret : List Bool)
    (hh : H.length=P.width) (hy : Y.length=P.width) (hs : secret.length=pairLen P) :
    (call P A).M.run (input P H (encodeTuple [Y,secret]))=
      (A.run (pub H Y)).map (fun z => encodeTuple [z,secret]) := by
  apply (followed _ _ _ _ (split_run P H Y secret hh hy hs)).trans
  apply Carry.run_onFirst A (bound P) (pub H Y) (encodeTuple [secret])
  simp [bound,pub,limbs2,encodeTuple_cons,encodeTuple_nil,hh,hy,hs];omega
end Foundations.OkamotoPublicRouting
