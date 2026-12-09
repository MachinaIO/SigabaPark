import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier

/-! The assumption supplies one public word to the stopped adaptive client.
Both worlds use the same parser and index distribution. -/
namespace Foundations.BonehFranklin.TicketExperiment
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open BonehBoyen.DBDHWrapper (fields)
noncomputable def parse (w : Word) : Option Ticket :=
  match decodeArgs 5 w with
  | some [a,u,h,c,z] => some ⟨a,u,h,c,z⟩
  | _ => none

noncomputable def consume (P : CP) (p : IBE.Params) (C : Components) (b : Bool)
    (A : Machine 3) (i : ℕ) (w : Word) : PMF (Word × State P) :=
  match parse w with
  | some d => experiment P p C d i b A
  | none => PMF.pure ([],{stopped:=true})

noncomputable def game (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (fake : Bool) :=
  (Probability.PMF.uniformOfFintype (Fin (A.time+1))).bind fun i =>
    (BonehBoyen.DBDHWrapper.game P.val fake).bind (consume P p C b A i.val)

theorem parsed (P : CP) (a β ρ z : ℕ) :
    parse (encodeTuple (fields P.val a β ρ z))=some (ticket P a β ρ z) := by
  unfold parse
  rw [show decodeArgs 5 (encodeTuple (fields P.val a β ρ z))=some (fields P.val a β ρ z) from CPACipher.decodeArgs_encodeTuple (fields P.val a β ρ z)]
  rfl

theorem law (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) :
    game P p C b A false=RealGuess.real P p C b A := by
  unfold game RealGuess.real BonehBoyen.DBDHWrapper.game
  simp only [Bool.false_eq_true,ite_false,Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure,BLSReference.scalar_law P,PMF.bind_bind,PMF.bind_map,PMF.pure_bind,
    Function.comp_apply,consume,parsed]

theorem event (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (E : StoppedEvent.Summary → Prop) (legal : ∀ t, E t → ∃ i, StoppedEvent.selected b t=some i) :
    prob (game P p C b A false) (fun z => z.2.stopped=false ∧ E (StoppedEvent.view z)) =
      prob (privacyExp P.val p C b A) (fun t => E (StoppedEvent.nativeView t)) / (A.time+1 : ℕ) := by
  rw [law]
  exact BonehBoyen.CertifiedVerifier.privacy P p C b A E legal
/-- After fixing the public master and marked identity point, the adaptive
client needs only the header and derived key to answer the challenge. -/
noncomputable def keyed (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (i : ℕ) (a β : Fin P.val.q) (hdr key : Word) :=
  let d := ticket P a β 0 0
  A.runWith (dispatch P p d (extraction P d)
    (fun m => (Cipher.enc C.cipherParams C.cipher key m).map fun ct => encodeTuple [hdr,ct]) i b)
    (encodeTuple [IBE.paramsWord p,d.masterTwist]) {}

noncomputable def readKey (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (i : ℕ) (a β : Fin P.val.q) (w : Word) : PMF (Word × State P) :=
  match decodeArgs 2 w with
  | some [hdr,key] => keyed P p C b A i a β hdr key
  | _ => PMF.pure ([],{stopped:=true})

noncomputable def keyGame (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (H k : ℕ) (fake : Bool) :=
  (Probability.PMF.uniformOfFintype (Fin (A.time+1))).bind fun i =>
    (BLSGroupROM.uniformScalar P).bind fun a => (BLSGroupROM.uniformScalar P).bind fun β =>
      (KDFHybrid.headerKey P H k C.kdf fake).bind (readKey P p C b A i.val a β)

theorem key_at_setup (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (i : ℕ) (a β ρ z : Fin P.val.q) :
    experiment P p C (ticket P a β ρ z) i b A =
      (KDF.eval C.kdfParams C.kdf (P.val.g2 ρ.val) (P.val.gt z.val)).bind
        (keyed P p C b A i a β (P.val.g2 ρ.val)) := by
  exact Freeze.adaptive P p (ticket P a β ρ z) (extraction P (ticket P a β ρ z)) i b
    (fun key m => (Cipher.enc C.cipherParams C.cipher key m).map fun ct => encodeTuple [P.val.g2 ρ.val,ct])
    _ A _

theorem ideal (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (H k : ℕ) (params : C.kdfParams=KDFHybrid.params P H k) :
    game P p C b A true=keyGame P p C b A H k false := by
  have read (i a β hdr key) : readKey P p C b A i a β (encodeTuple [hdr,key]) =
      keyed P p C b A i a β hdr key := by
    unfold readKey
    rw [show decodeArgs 2 (encodeTuple [hdr,key])=some [hdr,key] from CPACipher.decodeArgs_encodeTuple [hdr,key]]
  unfold game keyGame BonehBoyen.DBDHWrapper.game KDFHybrid.headerKey
  simp only [ite_true,Bool.false_eq_true,ite_false,Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure,BLSReference.scalar_law P,PMF.bind_bind,PMF.bind_map,PMF.pure_bind,
    Function.comp_def,consume,parsed,key_at_setup,read,params,KDFHybrid.X,KDFHybrid.Y]

end Foundations.BonehFranklin.TicketExperiment
