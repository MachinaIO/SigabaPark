import Definitions.Def_Foundations_SigncryptionCrossWire
import Definitions.Def_Foundations_RevocationTreeCipherCall

/-! # Native signcryption opening with a caller-supplied sender key
The machine verifies the recipient binding, decrypts under the fixed recipient
key and checks the sender binding in the plaintext before returning a message. -/
namespace Foundations.SigncryptionCrossOpen
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing TDFExchange SigncryptionCrossWire RevocationTree.Call
noncomputable def auth (B : ℕ) := single (SigncryptionSenderCheck.machine B)
noncomputable def verifyM (S : Impl Signature.sig) := single (S.machine Signature.Alg.verify)
noncomputable def decM (p : PKE.Params) (I : Impl PKE.sig) := single (GenericThresholdDecC.baseDec p I)

noncomputable def chain (B : ℕ) (V D : Machine) :=
  (Carry.onFirst V (128*(B+1))).andThenLin <| (router (rotate B).block).andThenLin <|
  (Carry.onFirst D (128*(B+1))).andThenLin <| (router (pack B).block).andThenLin <|
  (Carry.onFirst (auth B) (128*(B+1))).andThenLin (router (guardM B).block)

noncomputable def machine (B : ℕ) (sp : Signature.Params) (p : PKE.Params)
    (S : Impl Signature.sig) (I : Impl PKE.sig) (sk rid : W) :=
  (router (first B (Signature.paramsWord sp) (PKE.paramsWord p) sk rid).block).andThenLin
    (chain B (verifyM S) (decM p I))

theorem preserve (M : Machine) (a : W) (r : List W) (n : ℕ) (fit : (encodeTuple (a::r)).length≤n) :
    (Carry.onFirst M n).run (encodeTuple (a::r))=(M.run a).map (fun v => encodeTuple (v::r)) := by
  simpa only [encodeTuple_cons] using Carry.run_onFirst M n a (encodeTuple r) fit

private theorem short : ∀ w : W, (MultiTapeTM.unframe w).length≤w.length
  | true::_::r => by simp only [MultiTapeTM.unframe,List.length_cons];have ih:=short r;omega
  | [] | [true] | false::_ => by simp [MultiTapeTM.unframe]

theorem openedLength (s : W) : ∀ r : W,(SigncryptionSenderCheck.opened s r).length≤r.length+1
  | [] | false::_ => by simp [SigncryptionSenderCheck.opened]
  | true::t => by
    have bound (P : Prop) [Decidable P] (u v : W) (k : ℕ) (hu : u.length≤k) (hv : v.length≤k) :
        (if P then u else v).length≤k := by split <;> assumption
    apply bound
    · simp only [List.length_cons,SigncryptionSenderCheck.msg];have h:=short t;omega
    · simp

theorem run_chain (B : ℕ) (V D : Machine) (a b sid : W) (ha : a.length≤16*(B+1))
    (hb : b.length≤8*(B+1)) (hs : sid.length≤B) (hv : V.time≤B) (hd : D.time≤B) :
    (chain B V D).run (encodeTuple [a,b,sid]) =
      (V.run a).bind (fun v => (D.run b).map fun r =>
        if v=[true] then SigncryptionSenderCheck.opened sid r else [false]) := by
  rw [chain,Machine.run_andThenLin,preserve _ _ _ _ (by simp [GGM.length_encodeTuple'];omega),PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro v hvs
  have vl:=(MLoop.length_le_time_of_mem_run V a v hvs).trans hv
  simp only [Function.comp_apply,Machine.run_andThenLin,rotateLaw B v b sid vl hb hs,PMF.pure_bind]
  rw [preserve _ _ _ _ (by simp [GGM.length_encodeTuple'];omega),PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hrs
  have rl:=(MLoop.length_le_time_of_mem_run D b r hrs).trans hd
  have al : (auth B).run (encodeTuple [r,sid])=PMF.pure (SigncryptionSenderCheck.opened sid r) := by
    rw [auth,single_run,SigncryptionSenderCheck.run_machine B sid r hs rl,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  simp only [Machine.run_andThenLin,Function.comp_apply,packLaw B r sid v rl hs vl,PMF.pure_bind,
    preserve (auth B) (encodeTuple [r,sid]) [v] (128*(B+1)) (by simp [GGM.length_encodeTuple'];omega),al,PMF.pure_map,
    PMF.pure_bind,guardLaw B _ v ((openedLength sid r).trans (by omega)) vl]

theorem execution (B : ℕ) (sp : Signature.Params) (p : PKE.Params) (S : Impl Signature.sig) (I : Impl PKE.sig)
    (sk rid vk sid c sig : W)
    (fit : ∀ z∈[Signature.paramsWord sp,PKE.paramsWord p,sk,rid,vk,sid,c,sig],z.length≤B)
    (hv : (verifyM S).time≤B) (hd : (decM p I).time≤B) :
    (machine B sp p S I sk rid).run (encodeTuple [vk,sid,c,sig]) =
      (Signature.verify sp S vk (encodeTuple [c,rid]) sig).bind (fun v =>
        (PKE.dec p I sk c).map fun r => if v=[true] then PKE.encResult (SigncryptionCCAIdentity.openFor p sid r) else [false]) := by
  have hvk:=fit vk (by simp);have hc:=fit c (by simp);have hsig:=fit sig (by simp);have hsk:=fit sk (by simp)
  have hr:=fit rid (by simp);have hsp:=fit (Signature.paramsWord sp) (by simp);have hp:=fit (PKE.paramsWord p) (by simp)
  rw [machine,Machine.run_andThenLin,firstLaw _ _ _ _ _ _ _ _ _ fit,PMF.pure_bind,
    run_chain _ _ _ _ _ _ (by simp [ver,GGM.length_encodeTuple'];omega)
      (by simp [dec,GGM.length_encodeTuple'];omega) (fit sid (by simp)) hv hd]
  have ev : (verifyM S).run (ver (Signature.paramsWord sp) rid vk c sig)=
      Signature.verify sp S vk (encodeTuple [c,rid]) sig := by
    rw [verifyM,single_run,Signature.verify,Glue.out1_eq_map _ _ rfl];rfl
  have ed : (decM p I).run (dec (PKE.paramsWord p) sk c)=(PKE.dec p I sk c).map (GenericThresholdDecC.canonical p) := by
    rw [←GenericThresholdDecC.base_dec,decM,single_run,PKE.dec,Glue.out1_eq_map _ _ rfl];rfl
  rw [ev,ed]
  congr 1;funext v
  rw [PMF.map_comp]
  congr 1;funext r
  simp [Function.comp_def,GenericThresholdDecC.canonical,SigncryptionSenderCheck.canonical]

end Foundations.SigncryptionCrossOpen
