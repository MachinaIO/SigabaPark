import Definitions.Def_Foundations_AKECertificateStop
import Definitions.Def_Foundations_AKEPublicClassifier

/-! # Canonical wire parsing and a machine-based CA check
The extractor parses bounded packets with a recursive frame decoder, rejects
noncanonical encodings and only then runs the CA's public verification machine.
The resulting mark has the same law as testing for a fresh verified payload.
-/
namespace Foundations.AKEWireCheck
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEIncomingCertificates
open AKEPublicClassifier AKECertificateStop

def fields (arity : ℕ) (w : W) :=
  let xs := scan [] w
  if xs.length=arity ∧ encodeTuple xs=w then some xs else none

theorem canonical (n : ℕ) (w : W) : fields n w=decodeArgs n w := by
  classical
  unfold decodeArgs
  split
  next ok =>
    obtain ⟨arity,encoded⟩ := Classical.choose_spec ok
    have parsed : scan [] w=Classical.choose ok := (congrArg (scan []) encoded.symm).trans (parse (Classical.choose ok))
    simp [fields,parsed,arity,encoded]
  next no =>
    have bad : ¬((scan [] w).length=n ∧ encodeTuple (scan [] w)=w) := fun h => no ⟨_,h⟩
    simp [fields,bad]

def credential (w : W) : Option Cert := do
  match ←fields 4 w with
  | [id,ek,vk,stamp] => return ⟨⟨id,ek,vk⟩,stamp⟩
  | _ => none

def firstPacket (w : W) : Option AKEOnePartner.First := do
  match ←fields 2 w with
  | [n,c] => return ⟨n,←credential c⟩
  | _ => none

def replyPacket (w : W) : Option Reply := do
  match ←fields 3 w with
  | [c,s,a] => return ⟨c,s,←credential a⟩
  | _ => none

def candidate (q : Fin 7 × W) (s : State) : Option Cert := do
  if q.1≠3 then none else
  match ←fields 2 q.2 with
  | [idx,msg] =>
    if idx≠unary idx.length then none else
    let st ← s.sessions[idx.length]?
    if st.right then (firstPacket msg).map (·.cert) else (replyPacket msg).map (·.cert)
  | _ => none

theorem packet (q : Fin 7 × W) (s : State) : candidate q s=incoming q s := by
  have cred : credential=certOf := by funext w;simp only [credential,certOf,canonical];rfl
  have fst : firstPacket=firstOf := by funext w;simp only [firstPacket,firstOf,cred,canonical];rfl
  have snd : replyPacket=replyOf := by funext w;simp only [replyPacket,replyOf,cred,canonical];rfl
  simp only [candidate,incoming,parsed,canonical,fst,snd];rfl

noncomputable def verifyProgram (g : Config) (pk : W) (c : Cert) : ProbComp W :=
  let m := g.CA.machine Signature.Alg.verify
  (fun w => (decodeTuple 1 w).getD 0 []) <$>
    m.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) m.time
      (encodeTuple [Signature.paramsWord g.a,pk,payload c.owner,c.stamp])

theorem verification (g : Config) (pk : W) (c : Cert) : (verifyProgram g pk c).eval=check g pk c := by
  rw [verifyProgram,ProbComp.eval_map,check,Signature.verify,Glue.out1_eq_map _ _ rfl];rfl

noncomputable def mark (g : Config) (pk : W) (q : Fin 7 × W) (b : Base) : ProbComp (Option Cert) :=
  match candidate q b.1.1 with
  | none => pure none
  | some c =>
    if Signature.IsMsg g.a (payload c.owner) ∧ payload c.owner∉b.1.2.map Prod.fst then do
      let v ← verifyProgram g pk c
      return if v=[true] then some c else none
    else pure none

theorem mark_law (g : Config) (pk : W) (q : Fin 7 × W) (b : Base) :
    (mark g pk q b).eval=PMF.pure (detect g pk q b) := by
  classical
  unfold mark detect
  rw [packet]
  cases cnd : incoming q b.1.1 with
  | none => simp
  | some c =>
    obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det (g.CA.machine Signature.Alg.verify) (g.CA.deterministic _ rfl)
      (encodeTuple [Signature.paramsWord g.a,pk,payload c.owner,c.stamp])
    have actual : check g pk c=PMF.pure ((decodeTuple 1 w).getD 0 []) := by
      rw [check,Signature.verify,Glue.out1_eq_map _ _ rfl,hw,PMF.pure_map];rfl
    have inj : (PMF.pure ((decodeTuple 1 w).getD 0 [])=PMF.pure [true]) ↔ (decodeTuple 1 w).getD 0 []=[true] := by
      constructor
      · intro he; simpa using congrArg PMF.support he
      · intro he;rw [he]
    by_cases allowed : Signature.IsMsg g.a (payload c.owner) ∧ payload c.owner∉b.1.2.map Prod.fst
    · obtain ⟨legal,fresh⟩ := allowed
      by_cases accepted : (decodeTuple 1 w).getD 0 []=[true] <;>
        simp only [legal,fresh,not_false_eq_true,and_self,ite_true,ProbComp.eval_bind,verification,actual,
          PMF.pure_bind,ProbComp.eval_pure,Valid,inj,Option.filter,accepted] <;> simp_all [inj]
    · simp only [if_neg allowed,ProbComp.eval_pure]
      have no : ¬Valid g pk b.1.2 c := fun h => allowed ⟨h.1,h.2.1⟩
      simp [Option.filter,no]

noncomputable def saved (g : Config) (pk : W) (q : Fin 7 × W) (s : Monitor) : ProbComp (Option Cert) :=
  match s.2 with
  | some c => pure (some c)
  | none => mark g pk q s.1

theorem saved_law (g : Config) (pk : W) (q : Fin 7 × W) (s : Monitor) :
    (saved g pk q s).eval=PMF.pure (s.2.orElse (fun _ => detect g pk q s.1)) := by
  cases eq : s.2 <;> simp [saved,eq,mark_law]

end Foundations.AKEWireCheck
