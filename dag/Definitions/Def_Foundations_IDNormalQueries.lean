import Definitions.Def_Foundations_IDNormalHost
/-! # External randomness of the four-channel verifier
The only random operations of the normalized state machine are drawing a
transcript before impersonation and obtaining a challenge for a fresh slot.
A reused slot emits no oracle query. -/
namespace Foundations.IDNormalQueries
open SigabaNeo Cslib IDNamedFork IDNormalHost IDNormalSlot
def Spec (h : ℕ) : OracleSpec (Option W)
  | none => W
  | some _ => C h
noncomputable def source (h : ℕ) (T : PMF W) : (q : Option W) → PMF (Spec h q)
  | none => T
  | some _ => Probability.PMF.uniformOfFintype (C h)
noncomputable def step {r h : ℕ} (good : W → W → W → Prop) (q : Fin 4 × W) (s : S r h) :
    OracleComp (Spec h) (W × S r h) := do
  if q.1=0 then
    if s.1 then return ([],s)
    else return (← OracleComp.query none,s)
  else if q.1=1 then return ([],true,s.2)
  else if s.1 then
    match IDRepeatedHost.readSlot (r:=r) q.2 with
    | none => return ([],s)
    | some (i,w) =>
      if q.1=2 then
        match s.2 i with
        | .unused =>
          let c ← OracleComp.query (some w)
          let a := openReply w c
          return (a.1,true,Function.update s.2 i a.2)
        | _ => return ([],s)
      else
        let a := finish good (s.2 i) w
        return (a.1,true,Function.update s.2 i a.2)
  else return ([],s)
theorem interprets {r h : ℕ} (T : PMF W) (good : W → W → W → Prop) (q : Fin 4 × W) (s : S r h) :
    OracleComp.interpret (source h T) (step good q s)=handler T good q s := by
  obtain ⟨b,ss⟩ := s
  unfold step handler
  dsimp only
  split
  · split <;> simp [OracleComp.interpret_pure,OracleComp.interpret_bind,OracleComp.interpret_query,source,PMF.bind_pure_comp,Function.comp_def,PMF.monad_map_eq_map]
    all_goals rfl
  · split
    · simp [OracleComp.interpret_pure]
    · cases b
      · simp [OracleComp.interpret_pure]
      · simp only [ite_true,Bool.true_eq]
        cases v : IDRepeatedHost.readSlot (r:=r) q.2 with
        | none => simp [OracleComp.interpret_pure]
        | some pair =>
          obtain ⟨i,w⟩ := pair
          dsimp only
          by_cases op : q.1=2
          · cases e : ss i <;> simp [op,call,e,OracleComp.interpret_bind,OracleComp.interpret_query,
              OracleComp.interpret_pure,source,PMF.bind_pure_comp,PMF.map_comp,Function.comp_def,PMF.monad_map_eq_map]
            all_goals first | rfl | rw [← e,Function.update_eq_self]
          · simp [op,call,OracleComp.interpret_pure]
theorem native {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (A.runWith (fun q s => OracleComp.interpret (source h (IDTranscript.transcript p I vk sk)) (step good q s))
        x (empty r h)).map (fun a => (a.1,project keep a.2)) := by
  simp only [interprets]
  exact normalization p I vk sk keep good laws A x
end Foundations.IDNormalQueries
