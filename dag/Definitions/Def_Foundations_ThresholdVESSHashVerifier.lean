import Definitions.Def_Foundations_ThresholdVESSHashRoutes
import Definitions.Def_Foundations_ThresholdVESSPublicVerify

/-! The public salted verifier on a clocked tape, with an explicit shared
random-oracle cache, updated logs and a canonical fixed-width proof packet. -/
set_option maxHeartbeats 750000
namespace Foundations.ThresholdVESSHashVerifier
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Turing Cascade.PacketChain Cascade.PacketRoute ShamirRoot
open ThresholdVESSBitPlan ThresholdVESSSimLaw
open ThresholdGSProofStore (stateWord tableWord packed)
open ThresholdVESSHashRoutes
open ThresholdVESSSaltedROM (challenge)
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
noncomputable def machine (P k d w b D m t ell : ℕ) (x : Fin N → ZMod q) :=
  let chk := SigmaParallel.stage (ThresholdVESSBoardCheck.check P k d w b x)
  let respond := fun B => chain (decision B (List.replicate (b-ell) false)) (fun cap => first cap chk)
  (carry (ThresholdVESSHashRoutes.request D (toBits b 0) (PrimeShamirTapeSchemes.pack b x))
    (fun cap => ThresholdGSPublicHashMachine.stage cap m t ell)
    (fun B => chain (spread B) respond)).M

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)
def boardTail (w : ℕ) := encodeTuple [ThresholdRSAUnitTape.word w g.toMul.val,
  ThresholdVESSSimBatch.bases w (fun i => (pk i).toMul.val),ThresholdVESSBoardProof.encode H w d B]

theorem run (w b n D m t : ℕ) (h : ROM.Params) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (bits : 2^h.outLen≤q) (wide : h.outLen≤b) (st : ROM.State) (sized : ROMHashImpl.Sized h st)
    (a s u v salt : ROM.Word) (hsalt : salt.length=n)
    (shape : [a,s,u,v].map List.length=ThresholdVESSBoardCheck.frameSizes N d w b)
    (hm : st.table.length≤m) (ht : (tableWord st.table).length≤t) (he : h.outLen≤t)
    (hx : (ThresholdVESSProgrammedProof.addr (ThresholdVESSSaltedROM.statement H g pk x w b B) a salt).length≤t)
    (valid : (ThresholdVESSProgrammedProof.addr (ThresholdVESSSaltedROM.statement H g pk x w b B) a salt).length≤h.maxInput)
    (fits : (encodeTuple [boardTail H g pk B w,a,s,u,v,salt,stateWord st]).length≤D) :
    let raw := encodeTuple [a,s,u,v]
    let proof := ThresholdVESSProgrammedProof.reply salt raw
    (machine P k d w b D m t h.outLen x).run (encodeTuple [boardTail H g pk B w,a,s,u,v,salt,stateWord st])=
      (ThresholdVESSPublicVerify.run H g pk x B w b n h proof st).map (fun z => encodeTuple [[z.1],stateWord z.2]) := by
  intro raw proof
  let tail := boardTail H g pk B w
  let addr := ThresholdVESSProgrammedProof.addr (ThresholdVESSSaltedROM.statement H g pk x w b B) a salt
  have de : decodeTuple 2 proof=[salt,raw] := decodeTuple_encodeTuple [salt,raw]
  have dr : decodeTuple 4 raw=[a,s,u,v] := decodeTuple_encodeTuple [a,s,u,v]
  have ha : ThresholdVESSPublicVerify.address H g pk x B w b proof=addr := by
    simp [ThresholdVESSPublicVerify.address,de,ThresholdVESSProgrammedProof.head,dr,addr]
  let accept := fun ch => decide (output H g pk x B w b (challenge q ch)
    (transcript H g pk x B (challenge q ch) (ThresholdVESSSaltedChecker.coins b raw))=raw)
  have allowed : addr.length≤h.maxInput := valid
  have ideal : (ThresholdVESSPublicVerify.run H g pk x B w b n h proof st).map (fun z => encodeTuple [[z.1],stateWord z.2])=
      (ROM.hash h true addr st).bind (fun z => PMF.pure (encodeTuple [[accept z.1],stateWord z.2])) := by
    change _ = (ROM.hash h true addr st).bind (PMF.pure ∘ fun z => encodeTuple [[accept z.1],stateWord z.2])
    rw [PMF.bind_pure_comp]
    unfold ThresholdVESSPublicVerify.run
    simp only [de,List.getD_cons_zero,List.getD_cons_succ,ha,PMF.map_comp]
    apply congrArg (fun f => (ROM.hash h true addr st).map f)
    funext z
    simp [Function.comp_def,accept,hsalt,allowed,proof,eq_comm]
  rw [ideal]
  have req := request_run D (toBits b 0) (PrimeShamirTapeSchemes.pack b x) tail a s u v salt (stateWord st) fits
  have adr : addr=encodeTuple [encodeTuple [MultiTapeTM.frame (toBits b 0)++tail,PrimeShamirTapeSchemes.pack b x],a,salt] := by
    simp only [addr,ThresholdVESSProgrammedProof.addr,ThresholdVESSSaltedROM.statement,ThresholdVESSRawWires.fields,ZMod.val_zero]
    rfl
  rw [←adr] at req
  let capHash := fun C => ThresholdGSPublicHashMachine.stage C m t h.outLen
  let chk := SigmaParallel.stage (ThresholdVESSBoardCheck.check P k d w b x)
  let post := fun C => chain (decision C (List.replicate (b-h.outLen) false)) (fun E => first E chk)
  let finish := fun C => chain (spread C) post
  unfold machine
  apply carry_run (ThresholdVESSHashRoutes.request D (toBits b 0) (PrimeShamirTapeSchemes.pack b x)) capHash finish _ _ _ req (ROM.hash h true addr st) packed
  · intro bound
    exact ThresholdGSPublicHashMachine.run h _ m t [] addr st valid hm he hx ht ((field_len [encodeTuple [[],stateWord st,addr],tail,raw] _ (by simp)).trans bound)
  · intro z hz bound
    have mid := spread_run _ (packed z) tail raw bound
    apply pure_chain (spread _) post _ _ mid
    intro fit
    let ch := z.1
    let c := challenge q ch
    have len : ch.length=h.outLen := (ROMHashImpl.reply_size h true addr st valid sized z hz).1
    have lt : Schnorr.cval ch<2^h.outLen := (Schnorr.cval_lt ch).trans_le (by rw [len])
    have padding : ch++List.replicate (b-h.outLen) false=toBits b c.val := by
      have val : val ch=Schnorr.cval ch := (SchnorrM.cval_eq_val ch).symm
      have old := RSATDF.InvModP.word_eq len val
      have hc : c.val=Schnorr.cval ch := by simp [c,challenge,ZMod.val_natCast,Nat.mod_eq_of_lt (lt.trans_le bits)]
      rw [hc]
      conv_lhs => rw [old]
      exact RSATDF.Gen.toBits_pad wide lt
    have flat : packed z++encodeTuple [tail,raw]=encodeTuple [ch,stateWord z.2,tail,raw] := (GGMHM.encodeTuple_append' _ _).symm
    rw [flat] at fit ⊢
    have route := decision_run _ (List.replicate (b-h.outLen) false) ch (stateWord z.2) tail raw fit
    rw [padding] at route
    apply pure_chain (decision _ _) (fun E => first E chk) _ _ route
    intro room
    rw [first_run _ _ _ _ room]
    have exactCheck := ThresholdVESSBoardCheck.verify H g pk x B w b hw hn hb c a s u v shape
    change (ThresholdVESSBoardCheck.check P k d w b x).run (encodeTuple [MultiTapeTM.frame (toBits b c.val)++tail,raw])=PMF.pure [accept ch] at exactCheck
    rw [show (SigmaParallel.stage (ThresholdVESSBoardCheck.check P k d w b x)).M=ThresholdVESSBoardCheck.check P k d w b x from rfl,exactCheck,PMF.pure_map]
end Foundations.ThresholdVESSHashVerifier
