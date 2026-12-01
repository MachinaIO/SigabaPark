import Definitions.Def_Foundations_FDHGeneratedKeyGame
import Definitions.Def_Foundations_RSAFDHMachineGame

/-! # Linking the adaptive signature journal to a finite reveal strategy
The native signer records words in chronological order. The typed reveal
strategy prepends decoded queries. Their entire distributions agree under
reversal and canonical encoding, including malformed requests and repeats. -/
namespace Foundations.FDHAdaptiveJournal
open Classical SigabaNeo Cslib ROM FDHGeneratedKeyGame FDHMachineStrategy RevealInversion FDHSignatureExperiment
variable {I X Y : Type}
def journal (enc : I → Word) (sig : X → Word) (l : Transcript I X) : Table :=
  l.reverse.map fun r => (enc r.1,sig r.2)

theorem transfer (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk pk : Word) (c : Codec I X Y) (ys : I → Y) (v : I → X) (enc : I → Word)
    (domain : ∀ x,Signature.IsMsg p x ↔ (c.message x).isSome)
    (parse : ∀ x j,c.message x=some j → enc j=x)
    (hash : ∀ x,c.hash ys x=FDHWholeOracle.read h f (true,x))
    (sg : ∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [sk,x])=PMF.pure (c.signature (v j)))
    (A : Machine 2) :
    (A.runWith (FDHMachineStrategy.host c ys v) (encodeTuple [Signature.paramsWord p,pk]) []).map
      (Prod.map id (journal enc c.signature)) =
      A.runWith (FDHGeneratedKeyGame.channel h f i p none sk) (encodeTuple [Signature.paramsWord p,pk]) [] := by
  have step (q : Fin 2 × Word) (l : Transcript I X) :
      ((FDHMachineStrategy.host c ys v q l).map (Prod.map id (journal enc c.signature))) =
        FDHGeneratedKeyGame.channel h f i p none sk q (journal enc c.signature l) := by
    by_cases pub : q.1=1
    · simp [FDHMachineStrategy.host,ask,FDHGeneratedKeyGame.channel,pub,hash,OracleComp.interpret_pure]
      change (PMF.pure _).map _=_
      rw [PMF.pure_map];rfl
    · cases eq : c.message q.2 with
      | none =>
        have bad : ¬Signature.IsMsg p q.2 := by simp [domain,eq]
        simp [FDHMachineStrategy.host,ask,FDHGeneratedKeyGame.channel,pub,eq,bad,OracleComp.interpret_pure]
        change (PMF.pure _).map _=_
        rw [PMF.pure_map];rfl
      | some j =>
        have good : Signature.IsMsg p q.2 := (domain _).mpr (by simp [eq])
        simp [FDHMachineStrategy.host,ask,FDHGeneratedKeyGame.channel,pub,eq,good,sg _ _ eq,
          OracleComp.interpret_map,OracleComp.interpret_query,revealHost,journal,parse _ _ eq]
        change ((PMF.pure (v j,(j,v j)::l)).bind (fun r => PMF.pure (c.signature r.1,r.2))).map _=_
        simp [journal,parse _ _ eq]
  exact ProbOracleComp.runWith_map_state _ _ (journal enc c.signature) step (A.machine.runOracle _ _) []

noncomputable def accepted (p : Signature.Params) (verify : Word → Word → Bool)
    (out : Word) (log : Table) : Bool :=
  match decodeArgs 2 out with
  | some [m,s] => decide (Signature.IsMsg p m ∧ verify m s=true ∧ m∉log.map Prod.fst)
  | _ => false

theorem finishLaw (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (pk : Word) (verify : Word → Word → Bool)
    (good : ∀ m s,eval h f (first i Signature.Alg.verify p [pk,m,s])=PMF.pure (encBit (verify m s)))
    (r : Word × Table) :
    (outcome h f p i pk r).map (fun z => decide (Signature.Wins p z))=PMF.pure (accepted p verify r.1 r.2) := by
  classical
  unfold outcome accepted
  split
  next m s eq => cases v : verify m s <;> simp [good,Signature.Wins,v,encBit,eq]
  next => simp [Signature.Wins]

theorem fixedScore (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk pk : Word) (c : Codec I X Y) (ys : I → Y) (v : I → X) (enc : I → Word)
    (domain : ∀ x,Signature.IsMsg p x ↔ (c.message x).isSome)
    (parse : ∀ x j,c.message x=some j → enc j=x)
    (hash : ∀ x,c.hash ys x=FDHWholeOracle.read h f (true,x))
    (sg : ∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [sk,x])=PMF.pure (c.signature (v j)))
    (verify : Word → Word → Bool)
    (good : ∀ m s,eval h f (first i Signature.Alg.verify p [pk,m,s])=PMF.pure (encBit (verify m s)))
    (A : Machine 2) :
    ((A.runWith (FDHGeneratedKeyGame.channel h f i p none sk) (encodeTuple [Signature.paramsWord p,pk]) []).bind
      (outcome h f p i pk)).map (fun z => decide (Signature.Wins p z)) =
    (A.runWith (FDHMachineStrategy.host c ys v) (encodeTuple [Signature.paramsWord p,pk]) []).map
      (fun r => accepted p verify r.1 (journal enc c.signature r.2)) := by
  rw [PMF.map_bind,←transfer h f p i sk pk c ys v enc domain parse hash sg A,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  exact finishLaw _ _ _ _ _ _ good _
end Foundations.FDHAdaptiveJournal
