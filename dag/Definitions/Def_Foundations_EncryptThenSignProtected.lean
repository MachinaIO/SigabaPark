import Definitions.Def_Foundations_EncryptThenSignOutput
import Definitions.Def_Foundations_SaltedKeyGame
import Definitions.Def_Foundations_NonceTerminalCost

/-! # Protected signcryption integrity against a raw strong-signature forger
For fixed public encryption parameters, the protected encryption interface
generates fresh sender-bound ciphertexts and signs their recipient-bound
encodings. The reducer handles the adversary's complete adaptive run and its
final ciphertext, using the native signing challenger and verification game. -/
namespace Foundations.EncryptThenSignProtected
open SigabaNeo Cslib Cslib.Probability.PMF TDFExchange EncryptThenSignChannel
open SignatureExchangeDriver (W)
open EncryptThenSignOutput (extract)
abbrev Log := List (W × W)
def signed (g : Config) (ct : W × W) := (encodeTuple [ct.1,g.rid],ct.2)
noncomputable def honest (g : Config) (b : Signature.Params) (s : Impl Signature.sig) (sk : W)
    (q : Fin 1 × W) (l : Log) :=
  (encrypt g q.2).bind fun c => (Signature.sign b s sk (encodeTuple [c,g.rid])).map
    fun v => (encodeTuple [c,v],l++[(c,v)])
def Domain (g : Config) (b : Signature.Params) := ∀ m c,c∈(encrypt g m).support →
  Signature.IsMsg b (encodeTuple [c,g.rid])
noncomputable def output (g : Config) (A : Machine 1) :=
  router (EncryptThenSignOutput.route (A.time+g.rid.length) g.rid).block
noncomputable def reducer (g : Config) (A : Machine 1) (R : ℕ) :=
  let V := adapter g A R
  let F := output g A
  NonceTerminalMachine.machine V (NonceTerminalRoutines.core V F).time R F

theorem raw (g : Config) (b : Signature.Params) (s : Impl Signature.sig) (A : Machine 1)
    (dom : Domain g b) (x sk : W) :
    (reducer g A (s.machine Signature.Alg.sign).time).runWith (Signature.signOracle b s none sk) x [] =
    (A.runWith (honest g b s sk) x []).map (fun z => (extract g.rid z.1,z.2.map (signed g))) := by
  let O:=Signature.signOracle b s none sk
  let J := fun (q : Fin 1 × W) (l : Log) => (encrypt g q.2).bind fun c =>
    (O (0,encodeTuple [c,g.rid]) l).map fun z => (encodeTuple [c,z.1],z.2)
  have step (q : Fin 1 × W) (l : Log) : J q (l.map (signed g)) =
      (honest g b s sk q l).map (fun z => (z.1,z.2.map (signed g))) := by
    unfold J honest;rw [PMF.map_bind]
    apply bind_congr_on_support;intro c hc
    simp [O,Signature.signOracle,dom _ _ hc,PMF.map_comp,Function.comp_def,signed]
  have eq := ProbOracleComp.runWith_map_state (honest g b s sk) J (List.map (signed g))
    (fun q l => (step q l).symm) (A.machine.runOracle A.time x) []
  change (A.runWith _ x []).map _ = A.runWith _ x [] at eq
  rw [reducer,NonceTerminalMachine.run _ _ _ _ le_rfl _ (fun w => SaltedSigningRelay.signLength b s none sk (0,w)),execution]
  · change (A.runWith J x []).bind _=_
    rw [←eq,PMF.bind_map,←PMF.bind_pure_comp]
    apply bind_congr_on_support;intro z hz
    have h:=StreamCipher.length_output_le A _ x [] z hz
    simp only [Function.comp_apply]
    rw [output,EncryptThenSignOutput.law _ _ _ (by omega) (by omega),PMF.pure_map]
  · intro c l z hz;exact SaltedSigningRelay.signLength _ _ _ _ _ _ _ hz

noncomputable def trial (g : Config) (b : Signature.Params) (s : Impl Signature.sig)
    (A : Machine 1) : PMF Signature.Outcome :=
  (Signature.keyGen b s).bind fun k =>
    (A.runWith (honest g b s k.2) (SaltedKeyGame.publicWord b k.1) []).bind fun z =>
      match decodeArgs 2 z.1 with
      | some [c,v] => (Signature.verify b s k.1 (encodeTuple [c,g.rid]) v).map fun w =>
          (some (encodeTuple [c,g.rid],v),z.2.map (signed g),w)
      | _ => PMF.pure (none,z.2.map (signed g),[])

theorem integrity (g : Config) (b : Signature.Params) (s : Impl Signature.sig)
    (A : Machine 1) (dom : Domain g b) :
    Signature.forgeExp b s none (reducer g A (s.machine Signature.Alg.sign).time)=trial g b s A := by
  unfold Signature.forgeExp trial
  apply congrArg;funext k
  rw [raw _ _ _ _ dom,PMF.bind_map]
  apply congrArg;funext z
  simp only [Function.comp_apply,SaltedKeyGame.publicWord,extract]
  have empty : decodeArgs 2 []=none := by
    unfold decodeArgs;rw [dif_neg];rintro ⟨l,len,enc⟩
    cases l with
    | nil => simp at len
    | cons a l => simp [SigabaNeo.Tape.Prog.encodeTuple_cons] at enc
  generalize decodeArgs 2 z.1 = parsed
  rcases parsed with _|⟨_|⟨c,_|⟨v,_|⟨u,rest⟩⟩⟩⟩ <;> simp only [empty]
  rw [show decodeArgs 2 (encodeTuple [encodeTuple [c,g.rid],v])=some [encodeTuple [c,g.rid],v] from
    CPACipher.decodeArgs_encodeTuple [encodeTuple [c,g.rid],v]]


theorem fresh (g : Config) (b : Signature.Params) (c v : W) (l : Log) (w : W) :
    Signature.StronglyWins b (some (encodeTuple [c,g.rid],v),l.map (signed g),w) ↔
    Signature.IsMsg b (encodeTuple [c,g.rid]) ∧ w=[true] ∧ (c,v)∉l := by
  change (_ ∧ _ ∧ _ ∉ _) ↔ _
  have eq : (encodeTuple [c,g.rid],v)∈l.map (signed g) ↔ (c,v)∈l := by
    constructor
    · intro h;obtain ⟨⟨a,t⟩,ht,e⟩:=List.mem_map.mp h
      have h₁:=encodeTuple_injective (congrArg Prod.fst e)
      have h₂:=congrArg Prod.snd e
      simp [signed] at h₁ h₂;simpa [h₁,h₂] using ht
    · intro h;exact List.mem_map.mpr ⟨_,h,rfl⟩
  rw [eq]
end Foundations.EncryptThenSignProtected
