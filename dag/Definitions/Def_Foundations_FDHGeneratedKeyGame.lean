import Definitions.Def_Foundations_FDHAdaptiveSlot

/-! # Opening the generated-key signature experiment at a fixed ROM table
The native adversary remains an adaptive two-port machine, with its signing
journal initialized after key generation. The final verifier uses the same
table and the verification key generated for this run. -/
namespace Foundations.FDHGeneratedKeyGame
open SigabaNeo Cslib ROM FDHWholeOracle FDHSignatureExperiment
abbrev Values (h : ROM.Params) := Address h.maxInput → BitString h.outLen
noncomputable def eval {α : Type} (h : ROM.Params) (f : Values h) (C : Client α) :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (read h f q))) C
noncomputable def channel (h : ROM.Params) (f : Values h) (i : ROMSignature.Implementation) (p : Signature.Params)
    (lim : Option ℕ) (sk : Word) (q : Fin 2 × Word) (l : Table) : PMF (Word × Table) :=
  if q.1=1 then PMF.pure (read h f (true,q.2),l)
  else if Signature.IsMsg p q.2 ∧ lim.all (fun n => decide (l.length<n)) then
    (eval h f (first i Signature.Alg.sign p [sk,q.2])).map fun sg => (sg,l++[(q.2,sg)])
  else PMF.pure ([],l)

theorem query (h : ROM.Params) (f : Values h) (i : ROMSignature.Implementation) (p : Signature.Params)
    (lim : Option ℕ) (sk : Word) (q : Fin 2 × Word) (l : Table) :
    eval h f (inner i p lim sk q l)=channel h f i p lim sk q l := by
  by_cases op : q.1=1 <;> by_cases valid : Signature.IsMsg p q.2 ∧ lim.all (fun n => decide (l.length<n)) <;>
    simp [FDHSignatureExperiment.inner,channel,op,valid,eval,ProbOracleComp.query,OracleComp.sumHandler,
      OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.interpret_pure,PMF.bind_pure_comp]

theorem execution (h : ROM.Params) (f : Values h) (i : ROMSignature.Implementation) (p : Signature.Params)
    (lim : Option ℕ) (sk pk : Word) (A : Machine 2) :
    eval h f (attack i p lim pk sk A)=A.runWith (channel h f i p lim sk)
      (encodeTuple [Signature.paramsWord p,pk]) [] := by
  let J := inner i p lim sk
  let O := channel h f i p lim sk
  have step {α : Type} (C : ProbOracleComp (fun _ : Fin 2 × Word => Word) α) (l : Table) :
      eval h f ((OracleComp.interpret (m:=StateT Table Client) (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) J) C).run l) =
        ProbOracleComp.runWith O C l := by
    induction C generalizing l with
    | pure z => rfl
    | liftBind q k ih =>
      cases q with
      | inl n =>
        change eval h f ((ProbOracleComp.sample (ProbComp.unifFin n)) >>= fun b => _) = _
        simp only [eval,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,OracleComp.interpret_query]
        change (ProbComp.unifOracle n).bind _ = ((ProbComp.unifOracle n).map (fun b => (b,l))).bind _
        rw [PMF.bind_map]
        exact congrArg _ (funext fun b => ih b l)
      | inr q =>
        change eval h f ((J q l) >>= fun z => _) = (O q l).bind _
        unfold eval
        rw [OracleComp.interpret_bind]
        change (eval h f (J q l)).bind _ = _
        rw [show eval h f (J q l)=O q l from query ..]
        exact congrArg _ (funext fun z => ih z.1 z.2)
  exact step _ []

noncomputable def outcome (h : ROM.Params) (f : Values h) (p : Signature.Params)
    (i : ROMSignature.Implementation) (pk : Word) (r : Word × Table) : PMF Signature.Outcome :=
  match decodeArgs 2 r.1 with
  | some [m,sg] => (eval h f (first i Signature.Alg.verify p [pk,m,sg])).map fun v => (some (m,sg),r.2,v)
  | _ => PMF.pure (none,r.2,[])

theorem fixed (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (A : Machine 2) :
    eval h f (game i p lim A)=(eval h f (keys i p)).bind fun k =>
      (A.runWith (channel h f i p lim k.2) (encodeTuple [Signature.paramsWord p,k.1]) []).bind (outcome h f p i k.1) := by
  unfold game eval
  rw [OracleComp.interpret_bind]
  apply congrArg (PMF.bind _)
  funext k
  rw [OracleComp.interpret_bind,←execution h f i p lim k.2 k.1 A]
  apply congrArg (PMF.bind _)
  funext r
  unfold finish outcome
  split <;> simp_all [OracleComp.interpret_bind,OracleComp.interpret_pure,eval,PMF.bind_pure_comp]

theorem generated (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (A : Machine 2) :
    ROMSignature.forgeExp h p i lim A=
      (Probability.PMF.pi (fun _ : Address h.maxInput => Probability.PMF.uniformOfFintype (BitString h.outLen))).bind
      fun f => (eval h f (keys i p)).bind fun k =>
        (A.runWith (channel h f i p lim k.2) (encodeTuple [Signature.paramsWord p,k.1]) []).bind (outcome h f p i k.1) := by
  rw [exactGame]
  exact congrArg (PMF.bind _) (funext fun f => fixed h f p i lim A)
end Foundations.FDHGeneratedKeyGame
