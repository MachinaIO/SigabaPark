import Definitions.Def_Foundations_SigncryptionCCAIdentityWires
/-! # Raw two-channel signcryption identity reducer for adaptive CCA
On every external query the machine binds both messages to its sender or retains
the requested sender across ordinary CCA decryption. Replayed ciphertexts are
handled against the same live challenger state on both channels. -/
namespace Foundations.SigncryptionCCAIdentityDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
open SigncryptionCCAIdentityWires
open SignatureExchangeDriver (Ports Law)
def B (T L : ℕ) (s : W) := T+L+s.length+1
noncomputable def ports (T L : ℕ) (s : W) (j : Fin 2) : Ports :=
  let b:=B T L s
  let enc:=decide (j=PKE.encOp)
  ⟨router (first b s enc).block,last b enc,32*(b+1),L,b+1⟩
noncomputable def machine (s : W) (A : Machine 2) (L : ℕ) :=
  SigncryptionCCATransport.machine (ports A.time L s) A
noncomputable def law (T L : ℕ) (s : W) (j : Fin 2) : Law (ports T L s j) T := by
  let b:=B T L s
  let e:=decide (j=PKE.encOp)
  refine ⟨fun q=>PMF.pure (req b s e q),fun sv a=>PMF.pure (output e sv a),?_,?_,?_,?_⟩
  · intro q hq;rw [PMF.pure_map];exact request b s q e (by dsimp [b,B];omega) (by dsimp [b,B];omega)
  · intro q hq z hz;obtain rfl:=(PMF.mem_support_pure_iff ..).mp hz
    have h:=sizes b q
    change _≤32*(b+1) ∧ _≤32*(b+1)
    cases e <;> simp [req,GGM.length_encodeTuple'] <;> dsimp [b,B] at * <;> omega
  · intro q hq z hz a ha;obtain rfl:=(PMF.mem_support_pure_iff ..).mp hz
    rw [PMF.pure_map]
    change a.length≤L at ha
    exact resume b s q a e (by dsimp [b,B];omega) (by dsimp [b,B];omega)
  · intro q hq z hz a ha r hr;obtain rfl:=(PMF.mem_support_pure_iff ..).mp hr
    change a.length≤L at ha
    change (output e z.2 a).length≤b+1
    cases e
    · exact (SigncryptionCrossOpen.openedLength _ _).trans (by dsimp [b,B];omega)
    · dsimp [output,b,B];omega

def typed (T L : ℕ) (s : W) (q : Fin 2 × W) : SigncryptionCCAIdentity.Q :=
  if q.1=PKE.encOp then .inl (fields (B T L s) q.2) else .inr (fields (B T L s) q.2)

theorem once (T L : ℕ) (p : PKE.Params) (I : Impl PKE.sig) (s : W) (bit : Bool) (pk sk : W)
    (bound : ∀ q st,∀ z∈(PKE.ccaOracle p I false bit pk sk q st).support,z.1.length≤L)
    (q : Fin 2 × W) (st : List W) :
    SigncryptionCCATransport.oracle (law T L s) (PKE.ccaOracle p I false bit pk sk) q st =
      SigncryptionCCAIdentity.physical p I s bit pk sk (typed T L s q) st := by
  rcases q with ⟨j,q⟩
  let b:=B T L s
  let z:=fields b q
  let O:=PKE.ccaOracle p I false bit pk sk
  fin_cases j
  · change (PMF.pure (req b s true q)).bind _=_
    rw [PMF.pure_bind]
    change (O (PKE.encOp,encodeTuple [encodeTuple [z.1,s],encodeTuple [z.2,s]]) st).bind
      (fun a => (PMF.pure (a.1.take L)).map fun r => (r,a.2))=PMF.map _ _
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro a ha
    rw [PMF.pure_map,List.take_of_length_le (bound _ _ a ha)]
    rfl
  · change (PMF.pure (req b s false q)).bind _=_
    rw [PMF.pure_bind]
    change (O (PKE.decOp,z.1) st).bind (fun a =>
      (PMF.pure (SigncryptionSenderCheck.opened (MultiTapeTM.unframe (encodeTuple [z.2])) (a.1.take L))).map fun r => (r,a.2))=PMF.map _ _
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro a ha
    rw [PMF.pure_map,List.take_of_length_le (bound _ _ a ha),encodeTuple_single,MultiTapeTM.unframe_frame]
    change PMF.pure (SigncryptionSenderCheck.opened z.2 a.1,a.2)=PMF.pure (PKE.encResult (SigncryptionCCAIdentity.openFor p z.2 a.1),a.2)
    change a∈(PKE.ccaOracle p I false bit pk sk (PKE.decOp,z.1) st).support at ha
    simp only [PKE.ccaOracle,show PKE.decOp≠PKE.encOp by decide,ite_false] at ha
    split at ha
    · obtain rfl:=(PMF.mem_support_pure_iff ..).mp ha;rfl
    · obtain ⟨v,_,rfl⟩:=(PMF.mem_support_map_iff ..).mp ha
      simp only [SigncryptionSenderCheck.canonical,SigncryptionCCAIdentity.normalize]

theorem adaptive (p : PKE.Params) (I : Impl PKE.sig) (s : W) (bit : Bool) (pk sk x : W)
    (A : Machine 2) (L : ℕ) (ok : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support)
    (bound : ∀ q st,∀ z∈(PKE.ccaOracle p I false bit pk sk q st).support,z.1.length≤L) :
    (machine s A L).runWith (PKE.ccaOracle p I false bit pk sk) x []=
      A.runWith (fun q => SigncryptionCCAIdentity.bySender p I s bit pk sk (typed A.time L s q)) x [] := by
  rw [machine,SigncryptionCCATransport.execution _ _ (law A.time L s)]
  rw [show SigncryptionCCATransport.oracle (law A.time L s) (PKE.ccaOracle p I false bit pk sk)=
    (fun q st => SigncryptionCCAIdentity.physical p I s bit pk sk (typed A.time L s q) st) from
      funext (fun q => funext (once _ _ _ _ _ _ _ _ bound q))]
  let pr:=A.machine.runOracle A.time x
  let liftQ : Fin 2 × W → ProbOracleComp (fun _ : SigncryptionCCAIdentity.Q => W) W := fun (q : Fin 2 × W) => ProbOracleComp.query (typed A.time L s q)
  have h:=SigncryptionCCAIdentity.adaptive p I s bit pk sk ok hk (ProbOracleComp.simulate liftQ pr)
  have qq (O : SigncryptionCCAIdentity.Q → StateT (List W) PMF W) (q : Fin 2 × W) :
      ProbOracleComp.runWith O (liftQ q)=O (typed A.time L s q) :=
    funext fun st => ProbOracleComp.runWith_query O _ st
  simpa only [Machine.runWith,ProbOracleComp.runWith_simulate,qq,pr] using h
end Foundations.SigncryptionCCAIdentityDriver
