import Definitions.Def_Foundations_ThresholdGSProgrammableSetup

/-! # Stateful physical reconstruction for a programmable threshold GS reducer
The ordinary decryption result selects the share vector through the corrupt
evaluations installed at setup. The operation retains both the installed
view and the live proof-simulator state, including on rejected ciphertexts. -/
namespace Foundations.ThresholdGSProgrammableReconstruct
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter
open Cslib.Crypto.Protocols.SecretSharing ThresholdGSInternalSetup
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

def layout (view st : ROM.Word) := encodeTuple [view,st]
def splitW (B : ℕ) := cat (framed (field B 1)) (field B 2)
noncomputable def splitM (B : ℕ) := route B [1,2] (splitW B)
theorem split_run (B : ℕ) (reply view st : ROM.Word) (hi : (encodeTuple [reply,layout view st]).length≤B) :
    (splitM B).M.run (encodeTuple [reply,layout view st])=PMF.pure (encodeTuple [reply,view,st]) := by
  rw [splitM,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hi]
  have l (v) (hv : v∈[reply,layout view st]) := (field_len _ _ hv).trans hi
  simp (config:={decide:=true}) [splitW,cat,framed,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (l reply (by simp)),List.take_of_length_le (l (layout view st) (by simp)),layout,encodeTuple_cons]
  rw [List.take_of_length_le (show (MultiTapeTM.frame view ++ (MultiTapeTM.frame st ++ encodeTuple [])).length ≤ B from l (layout view st) (by simp))]

def argW (B : ℕ) := let f:=field B;tuple [tuple [f 1,f 2],tuple [f 2,f 3]]
noncomputable def argM (B : ℕ) := route B [1,2,3] (argW B)
theorem arg_run (B : ℕ) (reply view st : ROM.Word) (hi : (encodeTuple [reply,view,st]).length≤B) :
    (argM B).M.run (encodeTuple [reply,view,st])=PMF.pure (encodeTuple [encodeTuple [reply,view],layout view st]) := by
  rw [argM,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hi]
  have l (v) (hv : v∈[reply,view,st]) := (field_len _ _ hv).trans hi
  simp (config:={decide:=true}) [argW,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (l reply (by simp)),List.take_of_length_le (l view (by simp)),List.take_of_length_le (l st (by simp)),layout]

noncomputable def machine (w b B : ℕ) :=
  chain (splitM B) (fun c => chain (argM c) (fun d => ShamirRoot.first d (SigmaParallel.stage
    (ThresholdGSCompleteTape.stages (P:=P) p L num w b 0 1))))

theorem run (w b B : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (order : ∀ v : H,v^q=1)
    (g pk : (ZMod P)ˣ) (ys : L → ZMod q) (v : H) (u : Option H) (st : ROM.Word)
    (hi : (encodeTuple [ThresholdGSOracleTape.reply H w v u,layout (initial p L num w b g pk ys) st]).length≤B) :
    let store := layout (initial p L num w b g pk ys) st
    (machine (P:=P) p L num w b B).M.run (encodeTuple [ThresholdGSOracleTape.reply H w v u,store]) =
      PMF.pure (encodeTuple [ThresholdGSVectorGame.serialize H w (fun i => u.map fun z => ThresholdElGamalFull.publicShares p L v z ys i),store]) := by
  intro store
  apply pure_chain _ _ _ _ (split_run _ _ _ _ hi)
  intro fit
  apply pure_chain _ _ _ _ (arg_run _ _ _ _ fit)
  intro room
  rw [first_run _ _ _ _ room]
  change ((ThresholdGSCompleteTape.stages (P:=P) p L num w b 0 1).run _).map _=_
  rw [ThresholdGSCompleteTape.post H p L num w b 0 hw hn hb order g pk ys v u,PMF.pure_map]

end Foundations.ThresholdGSProgrammableReconstruct
