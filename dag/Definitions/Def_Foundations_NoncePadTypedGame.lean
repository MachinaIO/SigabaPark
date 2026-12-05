import Definitions.Def_Foundations_NoncePadFilteredGame

/-! A deterministic pad table in the compiled driver yields the typed, filtered
forgery game, including arbitrary malformed and repeated machine submissions. -/
namespace Foundations.NoncePadTypedGame
open SigabaNeo Cslib NonceWordFilter
open NoncePadPairJournal (Log triples finish route machine host)
open NonceWordGame (score)
noncomputable def typed {p : NonceMAC.Params} {Y : Type} (enc : Y → W) (f : Args p → Y)
    (q : Fin 1 × W) (s : Signed) : PMF (W × Signed) :=
  PMF.pure (match parse p q.2 s with
    | none => ([],s) | some v => (enc (f v),s++[entry v (enc (f v))]))
theorem run {p : NonceMAC.Params} {Y : Type} (enc : Y → W) (f : Args p → Y) (a : WordProgram) (s : Signed) :
    ProbOracleComp.runWith (typed enc f) a s=evaluate f (adapt enc a s) := by
  induction a using ProbOracleComp.induction generalizing s with
  | pure w => rfl
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind]
    simp only [ProbComp.eval_unifFin];exact congrArg (PMF.bind _) (funext fun i => ih i s)
  | query_bind q cont ih =>
    change ((typed enc f q s).bind fun z => ProbOracleComp.runWith _ (cont z.1) z.2)=_
    change _=evaluate f (adapt enc (.liftBind (.inr q) cont) s)
    rw [typed,PMF.pure_bind]
    cases h : parse p q.2 s with
    | none => simpa only [adapt,h] using ih [] s
    | some v =>
      simp only [adapt,h]
      change _=((PMF.pure (f v)).bind _)
      rw [PMF.pure_bind]
      exact ih _ _

theorem view {Y} (p : NonceMAC.Params) (g : W → W → W) (enc : Y → W) (f : Args p → Y)
    (ev : ∀ q : Args p,g q.1.val q.2.val=enc (f q)) (A : Machine 1) :
    ((machine p A).runWith (host p g) [] []).map (fun z => MAC.Accepts z.1)=
      (evaluate f (adapt enc (A.machine.runOracle A.time (NonceMAC.paramsWord p)) [])).map (score enc f) := by
  have step (q : Fin 1 × W) (s : Log) : typed enc f q (triples g s)=(route p g q s).map fun z => (z.1,triples g z.2) := by
    unfold typed NonceWordFilter.parse route
    cases eq : decodeArgs 2 q.2 with
    | none => simp
    | some xs =>
      rcases xs with _|⟨a,_|⟨v,_|⟨z,zs⟩⟩⟩ <;> try simp only [PMF.pure_map]
      simp only [triples,List.map_map,Function.comp_def]
      by_cases ok : NonceMAC.IsMsg p a ∧ NonceMAC.IsNonce p v ∧ v∉s.map Prod.snd
      · have eqv := ev (⟨a,ok.1⟩,⟨v,ok.2.1⟩)
        simp [ok,ok.1,ok.2.1,ok.2.2,entry,List.map_append] <;> simp_all
      · simp only [dif_neg ok,if_neg ok,PMF.pure_map]
  have endView (q : W) (s : Log) : score enc f (q,triples g s)=finish p g s q := by
    unfold score finish
    cases eq : decodeArgs 3 q with
    | none => rfl
    | some xs =>
      rcases xs with _|⟨a,_|⟨t,_|⟨v,_|⟨z,zs⟩⟩⟩⟩ <;> try rfl
      dsimp only
      by_cases ok : NonceMAC.IsMsg p a ∧ NonceMAC.IsNonce p v
      · rw [dif_pos ok,←ev (⟨a,ok.1⟩,⟨v,ok.2⟩)]
        have mem : (a,t,v)∈triples g s ↔ (a,v)∈s ∧ g a v=t := by
          constructor
          · rintro he
            obtain ⟨⟨x,y⟩,hx,e⟩ := List.mem_map.mp he
            obtain ⟨rfl,rfl,rfl⟩ := (show x=a ∧ g x y=t ∧ y=v by simpa using e)
            exact ⟨hx,rfl⟩
          · rintro ⟨hx,rfl⟩;exact List.mem_map.mpr ⟨(a,v),hx,rfl⟩
        by_cases same : g a v=t <;> simp [mem,ok.1,ok.2,same,eq_comm] <;> tauto
      · rw [dif_neg ok,decide_eq_false (by tauto)]
  have transfer := Relay.runWith_stateMap (route p g) (typed enc f) (triples g) step (A.machine.runOracle A.time (NonceMAC.paramsWord p)) []
  change ProbOracleComp.runWith (typed enc f) _ []=_ at transfer
  rw [←run,transfer]
  rw [machine,host,ThresholdOracleDriver.law _ _ _ _ _ _ _ (by intro w s z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;simp [encBit]) _ (by simp),
    PMF.pure_bind,PMF.map_bind,PMF.map_comp]
  rw [PMF.map];apply congrArg (PMF.bind _);funext z
  simp only [PMF.pure_map,Function.comp_apply,endView]
  cases finish p g z.2 z.1 <;> rfl
end Foundations.NoncePadTypedGame
