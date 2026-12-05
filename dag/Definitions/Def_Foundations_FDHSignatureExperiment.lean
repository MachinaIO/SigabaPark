import Definitions.Def_Foundations_FDHWholeOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # End-to-end eager interpretation of the shared-ROM signature game
Key generation, the native adversary, every signing execution, and final
verification are evaluated against one finite function. The complete output
includes malformed forgeries and the chronological signing journal. -/
namespace Foundations.FDHSignatureExperiment
open SigabaNeo Cslib ROM FDHWholeOracle
noncomputable def primitive (i : ROMSignature.Implementation) (a : Signature.Alg) (p : Signature.Params)
    (xs : List Word) : Client (List Word) :=
  decodeTuple (Signature.sig a).outputs.length <$> ProbOracleComp.simulate
    (fun q : Fin 1 × Word => ProbOracleComp.query (false,q.2))
    ((i.machine a).machine.runOracle (i.machine a).time (encodeTuple (Signature.paramsWord p::xs)))

noncomputable def keys (i : ROMSignature.Implementation) (p : Signature.Params) : Client (Word × Word) := do
  let xs ← primitive i Signature.Alg.keyGen p []
  return (xs.getD 0 [],xs.getD 1 [])
noncomputable def first (i : ROMSignature.Implementation) (a : Signature.Alg) (p : Signature.Params)
    (xs : List Word) : Client Word := do return (← primitive i a p xs).getD 0 []
noncomputable def inner (i : ROMSignature.Implementation) (p : Signature.Params) (lim : Option ℕ)
    (sk : Word) (q : Fin 2 × Word) (l : Table) : Client (Word × Table) := do
  if q.1=1 then return (← ProbOracleComp.query (true,q.2),l)
  if Signature.IsMsg p q.2 ∧ lim.all (fun n => decide (l.length<n)) then
    let sg ← first i Signature.Alg.sign p [sk,q.2]
    return (sg,l++[(q.2,sg)])
  return ([],l)

noncomputable def attack (i : ROMSignature.Implementation) (p : Signature.Params) (lim : Option ℕ)
    (pk sk : Word) (A : Machine 2) : Client (Word × Table) :=
  (OracleComp.interpret (m:=StateT Table Client)
    (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (inner i p lim sk)) (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord p,pk]))).run []

noncomputable def finish (i : ROMSignature.Implementation) (p : Signature.Params) (pk : Word)
    (r : Word × Table) : Client Signature.Outcome := do
  match decodeArgs 2 r.1 with
  | some [m,sg] => return (some (m,sg),r.2,← first i Signature.Alg.verify p [pk,m,sg])
  | _ => return (none,r.2,[])
noncomputable def game (i : ROMSignature.Implementation) (p : Signature.Params) (lim : Option ℕ)
    (A : Machine 2) : Client Signature.Outcome := do
  let k ← keys i p
  finish i p k.1 (← attack i p lim k.1 k.2 A)

theorem primitiveLaw (h : ROM.Params) (i : ROMSignature.Implementation) (a : Signature.Alg) (p : Signature.Params)
    (xs : List Word) (s : ROM.State) :
    ProbOracleComp.runWith (host h) (primitive i a p xs) s=i.run h a (Signature.paramsWord p) xs s := by
  unfold primitive ROM.Impl.run
  rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_simulate]
  have hx (q : Fin 1 × Word) : ProbOracleComp.runWith (host h) (ProbOracleComp.query (false,q.2)) =
      ROM.hash h false q.2 := funext fun t => ProbOracleComp.runWith_query .. 
  simp_rw [hx]
  rfl
theorem keyLaw (h : ROM.Params) (i : ROMSignature.Implementation) (p : Signature.Params) (s : ROM.State) :
    ProbOracleComp.runWith (host h) (keys i p) s=ROMSignature.keyGen h p i s := by
  simp [keys,ROMSignature.keyGen,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,primitiveLaw]
  rfl
theorem firstLaw (h : ROM.Params) (i : ROMSignature.Implementation) (a : Signature.Alg) (p : Signature.Params)
    (xs : List Word) (s : ROM.State) :
    ProbOracleComp.runWith (host h) (first i a p xs) s=i.out1 h a (Signature.paramsWord p) xs s := by
  simp [first,ROM.Impl.out1,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,primitiveLaw]
  rfl

noncomputable def signPort (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (sk : Word) (q : Fin 1 × Word) (s : Table × State) :=
  if Signature.IsMsg p q.2 ∧ lim.all (fun n => decide (s.1.length<n)) then
    (ROMSignature.sign h p i sk q.2 s.2).map fun t => (t.1,s.1++[(q.2,t.1)],t.2)
  else PMF.pure ([],s)
theorem channel (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (sk : Word) (q : Fin 2 × Word) (s : Table × State) :
    (ProbOracleComp.runWith (host h) (inner i p lim sk q s.1) s.2).map (fun z => (z.1.1,z.1.2,z.2)) =
    Fin.lastCases (liftGame (hash h true q.2)) (fun j => signPort h p i lim sk (j,q.2)) q.1 s := by
  obtain ⟨o,w⟩ := q
  fin_cases o
  · change _ = signPort h p i lim sk (0,w) s
    by_cases ok : Signature.IsMsg p w ∧ lim.all (fun n => decide (s.1.length<n))
    all_goals simp [inner,signPort,ok,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,
      firstLaw,ROMSignature.sign,PMF.map_bind,PMF.bind_pure_comp,PMF.map_comp,Function.comp_def]
  · change _ = liftGame (hash h true w) s
    simp [inner,liftGame,host,ProbOracleComp.runWith_query,PMF.map_comp,Function.comp_def]

theorem attacker (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (pk sk : Word) (A : Machine 2) (s : State) :
    ProbOracleComp.runWith (host h) (attack i p lim pk sk A) s =
    (runAdversary h A (signPort h p i lim sk) (encodeTuple [Signature.paramsWord p,pk]) ([],s)).map
      (fun z => ((z.1,z.2.1),z.2.2)) := by
  unfold attack runAdversary Machine.runWith
  rw [ProbOracleComp.runWith_run_interpret]
  congr 2
  funext q t
  exact channel h p i lim sk q t

theorem exactGame (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (A : Machine 2) :
    ROMSignature.forgeExp h p i lim A=eager h (game i p lim A) := by
  rw [←exchange]
  unfold game ROMSignature.forgeExp
  simp only [ProbOracleComp.runWith_bind,keyLaw,attacker,PMF.map_bind,PMF.bind_map,Function.comp_def]
  apply congrArg (PMF.bind _)
  funext k
  apply congrArg (PMF.bind _)
  funext r
  obtain ⟨x,l,s⟩ := r
  dsimp only
  unfold finish
  cases dec : decodeArgs 2 x with
  | none => simp [ProbOracleComp.runWith_pure]
  | some xs =>
    rcases xs with _|⟨m,_|⟨sg,_|⟨_,_⟩⟩⟩
    all_goals simp [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_map,firstLaw,ROMSignature.verify,
      PMF.map_comp,PMF.bind_pure_comp,Function.comp_def] <;> rfl

end Foundations.FDHSignatureExperiment
