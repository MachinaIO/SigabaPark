import Definitions.Def_Foundations_EncryptThenSignRecipients

/-! # Strong-signature extraction across adaptive sender-to-recipient encryption
One signing log contains all recipients, including adversarially supplied ones.
Projecting that log to the protected identity preserves exactly the ciphertext
and signature pairs needed for the final freshness test. -/
namespace Foundations.EncryptThenSignSenderGame
open SigabaNeo Cslib EncryptThenSignChannel SignatureExchangeDriver
open TDFExchange (router)
namespace Recipient
abbrev parse := EncryptThenSignRecipients.parse
abbrev pair := EncryptThenSignRecipients.pair
noncomputable abbrev enc := EncryptThenSignRecipients.encrypt
end Recipient
noncomputable def ports (g : Config) (T R : ℕ) : Ports :=
  let B:=scale g T R
  ⟨EncryptThenSignRecipients.prep g B,router (MerkleLeafPorts.pack B).block,4*B+2,R,4*B+2⟩
noncomputable def laws (g : Config) (T R : ℕ) : Law (ports g T R) T where
  request q := let r:=Recipient.parse (scale g T R) (q.take T);(Recipient.enc g r).map (Recipient.pair r.1)
  reply c s := PMF.pure (encodeTuple [c,s])
  first q hq := by dsimp only;rw [List.take_of_length_le hq];exact EncryptThenSignRecipients.prepLaw g T R q hq
  saved q hq x hx := by
    let r:=Recipient.parse (scale g T R) (q.take T)
    obtain ⟨c,hc,rfl⟩:=(PMF.mem_support_map_iff ..).mp hx
    have len:=ElGamalM.length_le_time_of_mem (cipher g) (EncryptThenSignRecipients.args g r) c (by rwa [EncryptThenSignRecipients.enc])
    have rid : r.1.length≤T := (EncryptThenSignRecipients.bounds ..).1.trans (List.length_take_le ..)
    change (encodeTuple [c,r.1]).length≤4*scale g T R+2 ∧ c.length≤4*scale g T R+2
    rw [PRFMAC.length_two];unfold scale;omega
  last q hq x hx a ha := by
    let r:=Recipient.parse (scale g T R) (q.take T)
    obtain ⟨c,hc,rfl⟩:=(PMF.mem_support_map_iff ..).mp hx
    have len:=ElGamalM.length_le_time_of_mem (cipher g) (EncryptThenSignRecipients.args g r) c (by rwa [EncryptThenSignRecipients.enc])
    change a.length≤R at ha
    rw [PMF.pure_map];exact MerkleLeafPorts.packLaw _ a c (by unfold scale;omega) (by unfold scale;omega)
  output q hq x hx a ha z hz := by
    let r:=Recipient.parse (scale g T R) (q.take T)
    obtain ⟨c,hc,rfl⟩:=(PMF.mem_support_map_iff ..).mp hx
    have len:=ElGamalM.length_le_time_of_mem (cipher g) (EncryptThenSignRecipients.args g r) c (by rwa [EncryptThenSignRecipients.enc])
    obtain rfl : z=encodeTuple [c,a] := by simpa [Recipient.pair,EncryptThenSignRecipients.pair] using hz
    change a.length≤R at ha
    change _≤4*scale g T R+2;rw [PRFMAC.length_two];unfold scale;omega

noncomputable def adapter (g : Config) (A : Machine 1) (R : ℕ) := machine (ports g A.time R) A
noncomputable def reducer (g : Config) (A : Machine 1) (R : ℕ) :=
  let V:=adapter g A R
  let F:=EncryptThenSignProtected.output g A
  NonceTerminalMachine.machine V (NonceTerminalRoutines.core V F).time R F

abbrev Triple := W × W × W
abbrev Log := List Triple
def entry (z : Triple) := (encodeTuple [z.1,z.2.1],z.2.2)
def protectedLog (g : Config) (l : Log) :=
  l.filterMap fun z => if z.2.1=g.rid then some (z.1,z.2.2) else none
theorem projected (g : Config) (l : Log) (c a : W) :
    (encodeTuple [c,g.rid],a)∈l.map entry ↔ (c,a)∈protectedLog g l := by
  constructor
  · intro h;obtain ⟨⟨v,r,sg⟩,hv,he⟩:=List.mem_map.mp h
    have hw:=congrArg (fun p : W × W => decodeArgs 2 p.1) he
    change decodeArgs 2 (encodeTuple [v,r])=decodeArgs 2 (encodeTuple [c,g.rid]) at hw
    rw [show decodeArgs 2 (encodeTuple [v,r])=some [v,r] from CPACipher.decodeArgs_encodeTuple [v,r],
        show decodeArgs 2 (encodeTuple [c,g.rid])=some [c,g.rid] from CPACipher.decodeArgs_encodeTuple [c,g.rid]] at hw
    have ⟨h1,h2⟩ : v=c ∧ r=g.rid := by simpa using hw
    have h3:=congrArg Prod.snd he
    change sg=a at h3
    exact List.mem_filterMap.mpr ⟨_,hv,by simpa [h1,h2] using congrArg (fun s : W => some (c,s)) h3⟩
  · intro h;obtain ⟨⟨v,r,sg⟩,hv,he⟩:=List.mem_filterMap.mp h
    by_cases hr : r=g.rid <;> simp [hr] at he
    exact List.mem_map.mpr ⟨_,hv,by simp [entry,hr,he.1,he.2]⟩

noncomputable def honest (g : Config) (T R : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (sk : W)
    (q : Fin 1 × W) (l : Log) :=
  let r:=Recipient.parse (scale g T R) (q.2.take T)
  (Recipient.enc g r).bind fun c => (Signature.sign b s sk (encodeTuple [c,r.1])).map
    fun a => (encodeTuple [c,a],l++[(c,r.1,a)])

noncomputable def Domain (g : Config) (b : Signature.Params) (T R : ℕ) := ∀ q : W,q.length≤T →
  let r:=Recipient.parse (scale g T R) q
  ∀ c,c∈(Recipient.enc g r).support → Signature.IsMsg b (encodeTuple [c,r.1])

theorem raw (g : Config) (b : Signature.Params) (s : Impl Signature.sig) (A : Machine 1)
    (dom : Domain g b A.time (s.machine Signature.Alg.sign).time) (x sk : W) :
    let R:=(s.machine Signature.Alg.sign).time
    (reducer g A R).runWith (Signature.signOracle b s none sk) x []=
      (A.runWith (honest g A.time R b s sk) x []).map fun z => (EncryptThenSignOutput.extract g.rid z.1,z.2.map entry) := by
  let R:=(s.machine Signature.Alg.sign).time
  let O:=Signature.signOracle b s none sk
  let h:=laws g A.time R
  have step (q : Fin 1 × W) (l : Log) : SignatureExchangeDriver.oracle h O q (l.map entry)=
      (honest g A.time R b s sk q l).map fun z => (z.1,z.2.map entry) := by
    let r:=Recipient.parse (scale g A.time R) (q.2.take A.time)
    change (((Recipient.enc g r).map (Recipient.pair r.1)).bind _) = ((Recipient.enc g r).bind _).map _
    rw [PMF.bind_map,PMF.map_bind];apply Probability.PMF.bind_congr_on_support;intro c hc
    change ((Signature.signOracle b s none sk (0,encodeTuple [c,r.1]) _).bind _)=_
    have legal : Signature.IsMsg b (encodeTuple [c,r.1]) := dom (q.2.take A.time) (List.length_take_le ..) c hc
    simp only [Signature.signOracle,legal,ite_false,ite_true,Option.all,true_and,PMF.bind_map,PMF.map_comp]
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support;intro a ha
    have len:=SaltedSigningRelay.signLength b s none sk (0,encodeTuple [c,r.1]) (l.map entry)
    have hw : a.length≤R := by
      apply len (a,l.map entry++[(encodeTuple [c,r.1],a)])
      simp [Signature.signOracle,legal];exact ha
    simp [h,laws,ports,Recipient.pair,EncryptThenSignRecipients.pair,List.take_of_length_le hw,entry,Function.comp_def];rfl
  have eq:=ProbOracleComp.runWith_map_state (honest g A.time R b s sk) (SignatureExchangeDriver.oracle h O)
    (List.map entry) (fun q l => (step q l).symm) (A.machine.runOracle A.time x) []
  change (A.runWith _ x []).map _=A.runWith _ x [] at eq
  dsimp only
  rw [reducer,NonceTerminalMachine.run _ _ _ _ le_rfl _ (fun w => SaltedSigningRelay.signLength b s none sk (0,w)),
    adapter,SignatureExchangeDriver.run _ _ h,←eq,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro z hz
  have len:=StreamCipher.length_output_le A _ x [] z hz
  simp only [Function.comp_apply]
  rw [EncryptThenSignProtected.output,EncryptThenSignOutput.law _ _ _ (by omega) (by omega),PMF.pure_map]
noncomputable def trial (g : Config) (b : Signature.Params) (s : Impl Signature.sig)
    (A : Machine 1) : PMF Signature.Outcome :=
  (Signature.keyGen b s).bind fun k =>
    (A.runWith (honest g A.time (s.machine Signature.Alg.sign).time b s k.2) (SaltedKeyGame.publicWord b k.1) []).bind fun z =>
      match decodeArgs 2 z.1 with
      | some [c,v] => (Signature.verify b s k.1 (encodeTuple [c,g.rid]) v).map fun w =>
          (some (encodeTuple [c,g.rid],v),z.2.map entry,w)
      | _ => PMF.pure (none,z.2.map entry,[])

theorem integrity (g : Config) (b : Signature.Params) (s : Impl Signature.sig)
    (A : Machine 1) (dom : Domain g b A.time (s.machine Signature.Alg.sign).time) :
    Signature.forgeExp b s none (reducer g A (s.machine Signature.Alg.sign).time)=trial g b s A := by
  unfold Signature.forgeExp trial
  apply congrArg;funext k
  rw [raw _ _ _ _ dom,PMF.bind_map]
  apply congrArg;funext z
  simp only [Function.comp_apply,SaltedKeyGame.publicWord,EncryptThenSignOutput.extract]
  have empty : decodeArgs 2 []=none := by
    unfold decodeArgs;rw [dif_neg];rintro ⟨l,len,enc⟩
    cases l with
    | nil => simp at len
    | cons a l => simp [SigabaNeo.Tape.Prog.encodeTuple_cons] at enc
  generalize decodeArgs 2 z.1 = parsed
  rcases parsed with _|⟨_|⟨c,_|⟨v,_|⟨u,rest⟩⟩⟩⟩ <;> simp only [empty]
  rw [show decodeArgs 2 (encodeTuple [encodeTuple [c,g.rid],v])=some [encodeTuple [c,g.rid],v] from
    CPACipher.decodeArgs_encodeTuple [encodeTuple [c,g.rid],v]]


end Foundations.EncryptThenSignSenderGame
