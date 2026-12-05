import Definitions.Def_Foundations_SigncryptionXYTape
import Definitions.Def_Foundations_SigncryptionSixChannels
/-! # Total chosen-identity admission for the signed six-port service
The original four-frame chosen-identity wire is checked before either local
or protected service is invoked. The gate uses the native grammar and
dispatch tape with dummy keys. No keys are exposed by admission. -/
namespace Foundations.SigncryptionInvalidIdentity
open SigabaNeo Cslib Turing SigncryptionXYTape
abbrev W := List Bool
abbrev Q := Bool × W
def packet (enc : Bool) (S R a b pk v : W) : Fin 6 × W :=
  if enc then (if a=S then 2 else 3,MultiTapeTM.frame b++MultiTapeTM.frame pk++v)
  else (if b=R then 4 else 5,encodeTuple [pk,a]++v)
def allowed (p : Signcryption.Params) (enc : Bool) (S R a b v : W) : Prop :=
  (if enc then a=S ∨ a=R else b=S ∨ b=R) ∧ (a,b)≠(S,R) ∧
    (if enc then b else a).length∈p.idLens ∧ (enc=true → v.length∈p.msgLens)
instance (p : Signcryption.Params) (enc : Bool) (S R a b v : W) : Decidable (allowed p enc S R a b v) := by
  unfold allowed;infer_instance
noncomputable def ideal (p : Signcryption.Params) (S R : W) (q : Q) : Option (Fin 6 × W) :=
  match decodeArgs 4 q.2 with
  | some [a,b,pk,v] => if allowed p q.1 S R a b v then some (packet q.1 S R a b pk v) else none
  | _ => none
noncomputable def unpack (enc : Bool) (S R : W) (w : W) : Option (Fin 6 × W) :=
  match decodeArgs 6 w with
  | some [_,k,a,l,b,v] => some (packet enc S R a b (if enc then l else k) v)
  | _ => none
theorem normalized (p : Signcryption.Params) (S R : W) (q : Q) :
    unpack q.1 S R (plan p q.1 [] S R [] [] q.2)=ideal p S R q := by
  have empty : decodeArgs 6 []=none := by
    cases h : decodeArgs 6 [] with
    | none=>rfl
    | some xs=>
      obtain ⟨hl,he⟩:=EtM.decodeArgs_some h
      cases xs with
      | nil=>simp at hl
      | cons a as=>have := congrArg List.length he;simp [SigabaNeo.Tape.Prog.encodeTuple_cons] at this
  have frame (a b c d e f : W) : decodeArgs 6 (encodeTuple [a,b,c,d,e,f])=some [a,b,c,d,e,f] :=
    CPACipher.decodeArgs_encodeTuple [a,b,c,d,e,f]
  rcases q with ⟨enc,w⟩
  unfold ideal
  simp only [plan,Prod.fst,Prod.snd]
  cases e : decodeArgs 4 w with
  | none => simp [unpack,empty]
  | some fs =>
    rcases fs with _|⟨a,_|⟨b,_|⟨pk,_|⟨v,_|⟨z,zs⟩⟩⟩⟩⟩
    all_goals try (simp [unpack,empty];done)
    cases enc <;> by_cases as' : a=S <;> by_cases ar : a=R <;> by_cases br : b=R <;> by_cases bs : b=S <;>
      simp_all [unpack,empty,frame,allowed,fields,dispatch,Prod.ext_iff] <;> split_ifs <;> simp_all
noncomputable def routed (p : Signcryption.Params) (S R : W) (T : ℕ) (q : Q) :=
  ((SigncryptionXYTape.machine p q.1 (T+S.length+R.length)).run (encodeTuple [[],S,R,[],[],q.2])).map
    (unpack q.1 S R)
theorem checked (p : Signcryption.Params) (S R : W) (T : ℕ) (q : Q) (hw : q.2.length≤T) :
    routed p S R T q=PMF.pure (ideal p S R q) := by
  rw [routed,evaluated,PMF.pure_map,normalized]
  intro w hw';simp at hw';rcases hw' with h|h|h|h|h <;> rw [h] <;> (try simp only [List.length_nil]) <;> omega
noncomputable def serve {U : Type} (O : Fin 6 × W → StateT U PMF W) (r : Option (Fin 6 × W)) (s : U) :=
  match r with
  | none=>PMF.pure ([],s)
  | some k=>O k s
noncomputable def physical {U : Type} (p : Signcryption.Params) (S R : W) (O : Fin 6 × W → StateT U PMF W)
    (q : Q) (s : U) := (routed p S R q.2.length q).bind (fun k=>serve O k s)
theorem adaptive {U α : Type} (p : Signcryption.Params) (S R : W) (O : Fin 6 × W → StateT U PMF W)
    (A : ProbOracleComp (fun _ : Q=>W) α) (u : U) :
    ProbOracleComp.runWith (physical p S R O) A u =
      ProbOracleComp.runWith (fun q s=>serve O (ideal p S R q) s) A u := by
  congr 1
  funext q s
  rw [physical,checked _ _ _ _ _ le_rfl,PMF.pure_bind]
end Foundations.SigncryptionInvalidIdentity
