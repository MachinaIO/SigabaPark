import Definitions.Def_Foundations_PKEPublicComparison
import Definitions.Def_Foundations_EncryptThenSignCCA

/-! # Cross-sender decryption against an ordinary PKE CCA challenger
The PKE challenge encrypts the canonical pair of message and sender identity.
Its ciphertext history forbids all later decryption of those ciphertexts.
Correctness makes this agree with allowing cross-sender requests: decryption
of a challenge ciphertext under a different claimed sender always rejects. -/
namespace Foundations.SigncryptionCCAIdentity
open SigabaNeo Cslib
abbrev W := List Bool
abbrev Q := (W × W) ⊕ (W × W)
abbrev Log := List W
def pair (m sid : W) := encodeTuple [m,sid]
noncomputable def openFor (p : PKE.Params) (sid : W) (r : W) : Option W := do
  let v ← PKE.decodeResult p r
  let [m,s] ← decodeArgs 2 v | none
  if s=sid then some m else none
def legal (p : PKE.Params) (sid a b : W) := PKE.IsMsg p (pair a sid) ∧ PKE.IsMsg p (pair b sid) ∧ a.length=b.length
instance (p : PKE.Params) (sid a b : W) : Decidable (legal p sid a b) := by unfold legal;infer_instance
noncomputable def query (sid : W) : Q → Fin 2 × W
  | .inl (m,n) => (PKE.encOp,encodeTuple [pair m sid,pair n sid])
  | .inr (c,_) => (PKE.decOp,c)
noncomputable def decoded (p : PKE.Params) : Q → W → W
  | .inl _,r => r
  | .inr (_,s),r => PKE.encResult (openFor p s r)
noncomputable def physical (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (b : Bool) (pk sk : W)
    (q : Q) (l : Log) := (PKE.ccaOracle p I false b pk sk (query sid q) l).map (Prod.map (decoded p q) id)
noncomputable def bySender (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (b : Bool) (pk sk : W) :
    Q → Log → PMF (W × Log)
  | .inl (m,n),l => if legal p sid m n then
      (PKE.enc p I pk (pair (if b then n else m) sid)).map fun c => (c,l++[c])
    else PMF.pure ([],l)
  | .inr (c,s),l => if s=sid ∧ c∈l then PMF.pure (PKE.encResult none,l)
    else (PKE.dec p I sk c).map fun r => (PKE.encResult (openFor p s r),l)

def Good (p : PKE.Params) (I : Impl PKE.sig) (sid pk : W) (l : Log) :=
  ∀ c∈l,∃ m,PKE.IsMsg p (pair m sid) ∧ c∈(PKE.enc p I pk (pair m sid)).support
theorem scopedGood (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (b : Bool) (pk sk : W) (q : Q)
    (l : Log) (hl : Good p I sid pk l) (z : W × Log) (hz : z∈(bySender p I sid b pk sk q l).support) :
    Good p I sid pk z.2 := by
  rcases q with ⟨m,n⟩|⟨c,s⟩ <;> simp only [bySender] at hz
  · split at hz
    next yes =>
      obtain ⟨ct,hc,rfl⟩:=(PMF.mem_support_map_iff ..).mp hz
      intro v hv;rcases List.mem_append.mp hv with h|h
      · exact hl v h
      · have eq : v=ct := by simpa using h
        exact ⟨_,by cases b <;> first | exact yes.1 | exact yes.2.1,eq ▸ hc⟩
    · rw [PMF.mem_support_pure_iff] at hz;exact hz ▸ hl
  · split at hz
    · rw [PMF.mem_support_pure_iff] at hz;exact hz ▸ hl
    · obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff ..).mp hz;exact hl

theorem normalize (p : PKE.Params) (w s : W) :
    openFor p s (PKE.encResult (PKE.decodeResult p w))=openFor p s w := by
  cases w with
  | nil => rfl
  | cons a v =>
    cases a with
    | false => rfl
    | true => by_cases ok : PKE.IsMsg p v <;> simp [openFor,PKE.decodeResult,ok,PKE.encResult]

theorem step (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (b : Bool) (pk sk : W)
    (correct : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support) (q : Q) (l : Log)
    (hl : Good p I sid pk l) : physical p I sid b pk sk q l=bySender p I sid b pk sk q l := by
  rcases q with ⟨m,n⟩|⟨c,s⟩
  · have lengths : (pair m sid).length=(pair n sid).length ↔ m.length=n.length := by
      simp only [pair,PRFMAC.length_two];omega
    have parsed : decodeArgs 2 (encodeTuple [pair m sid,pair n sid])=some [pair m sid,pair n sid] :=
      CPACipher.decodeArgs_encodeTuple [pair m sid,pair n sid]
    by_cases ok : PKE.IsMsg p (pair m sid) ∧ PKE.IsMsg p (pair n sid) ∧ m.length=n.length <;> cases b <;>
      simp [physical,query,bySender,PKE.ccaOracle,PKE.encAnswer,parsed,lengths,ok,legal,decoded,PMF.pure_map,
        PMF.map_comp,Function.comp_def,Prod.map_def,←Function.id_def,PMF.map_id]
  · simp only [physical,query,bySender,PKE.ccaOracle,show PKE.decOp≠PKE.encOp by decide,ite_false]
    by_cases old : c∈l
    · simp only [old,ite_true,PMF.pure_map, and_true]
      by_cases same : s=sid
      · simp only [same,ite_true];rfl
      · simp only [same,ite_false]
        obtain ⟨m,hm,hc⟩:=hl c old
        change PMF.pure (PKE.encResult none,l)=_
        symm;apply Glue.map_eq_pure_of_support;intro r hr
        rw [PKE.PublicComparison.decrypt_support p I correct hk hm hc hr]
        have pp : decodeArgs 2 (pair m sid)=some [m,sid] := CPACipher.decodeArgs_encodeTuple [m,sid]
        simp [openFor,PKE.decodeResult_encResult_some _ _ hm,pp,Ne.symm same]
    · simp only [old,ite_false,and_false,PMF.map_comp]
      congr 1;funext v;simp [Function.comp_def,decoded,normalize]

theorem adaptive {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (b : Bool) (pk sk : W)
    (correct : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support)
    (A : ProbOracleComp (fun _ : Q => W) α) :
    ProbOracleComp.runWith (physical p I sid b pk sk) A []=
      ProbOracleComp.runWith (bySender p I sid b pk sk) A [] := by
  have eq:=ProbOracleComp.runWith_map_state_of_invariant (bySender p I sid b pk sk) (physical p I sid b pk sk)
    id (Good p I sid pk) (fun q l h a t hz =>scopedGood _ _ _ _ _ _ q l h (a,t) hz)
    (by intro q l h;change PMF.map id _=physical p I sid b pk sk q l;rw [PMF.map_id,step _ _ _ _ _ _ correct hk q l h]) A [] (by simp [Good])
  change PMF.map id _=_ at eq
  rw [PMF.map_id] at eq;exact eq.symm
noncomputable def relay (p : PKE.Params) (sid : W) (q : Q) : ProbOracleComp (fun _ : Fin 2 × W => W) W :=
  (decoded p q) <$> ProbOracleComp.query (query sid q)

theorem challenger {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (b : Bool) (pk sk : W)
    (correct : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support)
    (A : ProbOracleComp (fun _ : Q => W) α) :
    ProbOracleComp.runWith (PKE.ccaOracle p I false b pk sk) (ProbOracleComp.simulate (relay p sid) A) [] =
      ProbOracleComp.runWith (bySender p I sid b pk sk) A [] := by
  rw [←adaptive p I sid b pk sk correct hk A,ProbOracleComp.runWith_simulate]
  congr 1

end Foundations.SigncryptionCCAIdentity
