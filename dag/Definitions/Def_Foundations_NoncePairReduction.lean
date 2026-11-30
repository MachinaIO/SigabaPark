import Definitions.Def_Foundations_MultiKeyProgramHybrid
import Definitions.Def_Foundations_NonceMaskReduction

namespace Foundations.NoncePairReduction
open SigabaNeo Cslib FreshNonceHybrid
open NonceMaskReduction (Program)
open NonceCounterSchedule.Game (parse)
open MultiKeyChallenge (msg)

noncomputable def readPair (p : NonceCipher.Params) (q : Query) : Option (Fin (2^p.nonceLen) × (Word × Word)) := do
  let some [x,y,z] := decodeArgs 3 q.2 | none
  if NonceCipher.IsMsg p x ∧ NonceCipher.IsMsg p y ∧ x.length=y.length ∧ z.length=p.nonceLen then
    return (BitString.equivFin _ (PRF.wordFun _ z),(x,y))
  else none

theorem parsed (p : NonceCipher.Params) (b : Bool) (q : Query) :
    (readPair p q).map (fun z => (z.1,msg b z.2)) = parse p b q := by
  rcases h : decodeArgs 3 q.2 with _|⟨_|⟨x,_|⟨y,_|⟨z,_|⟨w,ws⟩⟩⟩⟩⟩ <;> simp only [parse,readPair,h] <;> try rfl
  split <;> rfl

theorem legal (p : NonceCipher.Params) (q : Query) (z : Fin (2^p.nonceLen) × (Word × Word))
    (h : readPair p q=some z) : NonceCipher.IsMsg p z.2.1 ∧ NonceCipher.IsMsg p z.2.2 ∧ z.2.1.length=z.2.2.length := by
  unfold readPair at h
  rcases e : decodeArgs 3 q.2 with _|⟨_|⟨x,_|⟨y,_|⟨v,_|⟨w,ws⟩⟩⟩⟩⟩ <;> simp only [e] at h <;> try contradiction
  split at h
  · rename_i hv
    cases h
    exact ⟨hv.1,hv.2.1,hv.2.2.1⟩
  · contradiction

noncomputable def action (p : NonceCipher.Params) (skip : ℕ) (q : Query) :
    StateT (List (Fin (2^p.nonceLen))) Program Word := fun used =>
  match readPair p q with
  | none => pure ([],used)
  | some (i,xy) => if i∈used then pure ([],used) else
    (fun c : Word => (c.drop skip,i::used)) <$> ProbOracleComp.query (0,encodeTuple [xy.1,xy.2])

noncomputable def translate {α : Type} (p : NonceCipher.Params) (skip : ℕ) (P : Program α) :
    StateT (List (Fin (2^p.nonceLen))) Program α :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun j used => (fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) (action p skip)) P

theorem sim {α : Type} (p : NonceCipher.Params) (E : Cipher.Params) (he : p.msgLens=E.msgLens)
    (b : Bool) (skip : ℕ) (ans : Word → PMF Word) (P : Program α) (used : List (Fin (2^p.nonceLen))) :
    (ProbOracleComp.runWith (CPACipher.cpaOracle E ans b) (translate p skip P used) ()).map Prod.fst =
      ProbOracleComp.runWith (handler (parse p b) (fun _ m => (ans m).map (List.drop skip))) P used := by
  induction P using ProbOracleComp.induction generalizing used with
  | pure a => change (ProbOracleComp.runWith _ (pure (a,used)) ()).map Prod.fst = _;simp
  | sample_bind j cont ih =>
    simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,OracleComp.interpret_query]
    change (ProbOracleComp.runWith _ ((((fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) >>= _)) ()).map Prod.fst = _
    rw [bind_map_left,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext fun x => ih x used)
  | query_bind q cont ih =>
    change (ProbOracleComp.runWith _ (action p skip q used >>= _) ()).map Prod.fst = _
    rw [ProbOracleComp.runWith_bind,PMF.map_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    conv_rhs => lhs; unfold handler; rw [←parsed]
    cases h : readPair p q with
    | none => simp only [action,handler,h,Option.map_none,ProbOracleComp.runWith_pure,PMF.pure_bind];exact ih [] used
    | some z =>
      obtain ⟨i,x,y⟩ := z
      obtain ⟨hx,hy,hlen⟩ := legal _ _ _ h
      have ex : Cipher.IsMsg E x := by change x.length ∈ E.msgLens;rw [←he];exact hx
      have ey : Cipher.IsMsg E y := by change y.length ∈ E.msgLens;rw [←he];exact hy
      by_cases hu : i∈used
      · simp only [action,handler,h,Option.map_some,if_pos hu,ProbOracleComp.runWith_pure,PMF.pure_bind]
        exact ih [] used
      simp only [action,handler,h,Option.map_some,if_neg hu,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
        CPACipher.cpaOracle,CPACipher.lorPair_encodeTuple E b x y ex ey hlen,PMF.bind_map,Function.comp_def,
        PMF.map_comp]
      exact congrArg _ (funext fun y => ih (y.drop skip) (i::used))

theorem calls {α : Type} (p : NonceCipher.Params) (skip : ℕ) {P : Program α} {Q : ℕ}
    (hp : ProbOracleComp.IsQueryBounded P Q) (used : List (Fin (2^p.nonceLen))) :
    ProbOracleComp.IsQueryBounded (translate p skip P used) Q := by
  induction hp generalizing used with
  | pure a j => exact .pure _ _
  | liftBind q cont j _ ih =>
    cases q with
    | inl k =>
      change OracleComp.IsCostBounded _ ((((fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin k)) >>= _)) j
      rw [bind_map_left]
      exact OracleComp.IsCostBounded.liftBind (.inl k) _ _ (fun a => ih a used)
    | inr q =>
      change OracleComp.IsCostBounded _ (action p skip q used >>= _) (j+1)
      cases h : readPair p q with
      | none => simp only [action,h,pure_bind];exact (ih [] used).mono (Nat.le_succ _)
      | some z =>
        obtain ⟨i,x,y⟩ := z
        by_cases hu : i∈used
        · simp only [action,h,if_pos hu,pure_bind];exact (ih [] used).mono (Nat.le_succ _)
        simp only [action,h,if_neg hu,bind_map_left]
        exact OracleComp.IsCostBounded.liftBind (Sum.inr (0,encodeTuple [x,y])) _ j (fun c => ih (c.drop skip) (i::used))

noncomputable def program (p : NonceCipher.Params) (skip : ℕ) (A : Machine 1) : Program Word :=
  Prod.fst <$> translate p skip (A.machine.runOracle A.time (NonceCipher.paramsWord p)) []

theorem program_calls (p : NonceCipher.Params) (skip : ℕ) (A : Machine 1) :
    ProbOracleComp.IsQueryBounded (program p skip A) A.time := by
  unfold program
  rw [← bind_pure_comp]
  exact OracleComp.IsCostBounded.bind (calls p skip (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1 []) (m := 0) (fun _ => .pure _ _)

theorem acceptance (p : NonceCipher.Params) (E : Cipher.Params) (he : p.msgLens=E.msgLens)
    (b : Bool) (skip : ℕ) (ans : Word → PMF Word) (A : Machine 1) :
    outputsOne (ProbOracleComp.runWith (CPACipher.cpaOracle E ans b) (program p skip A) ()) =
    outputsOne (A.runWith (handler (parse p b) (fun _ m => (ans m).map (List.drop skip))) (NonceCipher.paramsWord p) []) := by
  rw [program,ProbOracleComp.runWith_map,Machine.runWith,←sim p E he b skip ans]
  unfold outputsOne prob
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  rfl

end Foundations.NoncePairReduction
