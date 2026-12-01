import Definitions.Def_Foundations_SigncryptionCCAIdentity

/-! # Encrypt-then-sign confidentiality over the ordinary two-channel CCA oracle
The combined program signs left-or-right challenge ciphertexts, verifies
decryption requests, and handles cross-user encryption and decryption through
the encrypt-then-sign channels. Its external PKE oracle maintains a single
challenge-ciphertext history across claimed sender identities. -/
namespace Foundations.SigncryptionCCAChannels
open SigabaNeo Cslib
open EncryptThenSignIntegrity (Keys)
abbrev W := List Bool
def unpack : W → Option W
  | true::v => some v
  | _ => none
theorem unpack_enc (v : Option W) : unpack (PKE.encResult v)=v := by cases v <;> rfl
noncomputable def port (q : EncryptThenSignCCA.HQ) :
    ProbOracleComp (fun _ : SigncryptionCCAIdentity.Q => W) (EncryptThenSignCCA.HReply q) :=
  match q with
  | .inl mn => ProbOracleComp.query (.inl mn)
  | .inr cs => unpack <$> ProbOracleComp.query (.inr cs)
noncomputable def signed {α : Type} (K : Keys) (A : ProbOracleComp EncryptThenSignCCA.Reply α) :=
  ProbOracleComp.simulate port (ProbOracleComp.simulate (EncryptThenSignCCA.handler K) A)
noncomputable def reducer {α : Type} (p : PKE.Params) (K : Keys) (A : ProbOracleComp EncryptThenSignCCA.Reply α) :=
  ProbOracleComp.simulate (SigncryptionCCAIdentity.relay p K.s) (signed K A)
noncomputable def channel (p : PKE.Params) (I : Impl PKE.sig) (K : Keys) (b : Bool) (pk sk : W)
    (q : EncryptThenSignCCA.Q) (log : List W) :=
  ProbOracleComp.runWith (SigncryptionCCAIdentity.bySender p I K.s b pk sk)
    (ProbOracleComp.simulate port (EncryptThenSignCCA.handler K q)) log

theorem adaptive {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (K : Keys) (b : Bool) (pk sk : W)
    (correct : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support) (A : ProbOracleComp EncryptThenSignCCA.Reply α) :
    ProbOracleComp.runWith (PKE.ccaOracle p I false b pk sk) (reducer p K A) []=
      ProbOracleComp.runWith (channel p I K b pk sk) A [] := by
  rw [reducer,SigncryptionCCAIdentity.challenger _ _ _ _ _ _ correct hk,signed,ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate]
  congr 1
  funext q l
  exact (ProbOracleComp.runWith_simulate _ _ _ _).symm

theorem challenge (p : PKE.Params) (I : Impl PKE.sig) (K : Keys) (b : Bool) (pk sk m n : W) (log : List W)
    (allowed : EncryptThenSignCCA.allowed K m n=true) (legal : SigncryptionCCAIdentity.legal p K.s m n) :
    channel p I K b pk sk (.inl (m,n)) log =
      (PKE.enc p I pk (SigncryptionCCAIdentity.pair (if b then n else m) K.s)).bind (fun c =>
        (K.sign true (c,K.r)).eval.map (fun sig => (some (c,sig),log++[c]))) := by
  simp [channel,ProbOracleComp.runWith_simulate,EncryptThenSignCCA.handler,allowed,port,
    ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure,SigncryptionCCAIdentity.bySender,legal,PMF.bind_map,PMF.pure_map,PMF.map_bind,
    Function.comp_def,PMF.map]

theorem crossDecrypt (p : PKE.Params) (I : Impl PKE.sig) (K : Keys) (b : Bool) (pk sk sid vk c sig : W)
    (log : List W) (ok : K.validI sid=true) (cross : sid≠K.s) (ver : K.verify vk (c,K.r) sig=true) :
    channel p I K b pk sk (.inr (.inr (.inr (true,sid,vk,(c,sig))))) log =
      (PKE.dec p I sk c).map (fun r => (SigncryptionCCAIdentity.openFor p sid r,log)) := by
  simp [channel,ProbOracleComp.runWith_simulate,EncryptThenSignCCA.handler,ok,cross,ver,port,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_map,SigncryptionCCAIdentity.bySender,
    PMF.map_comp,Function.comp_def,unpack_enc,Prod.map_def]
end Foundations.SigncryptionCCAChannels
