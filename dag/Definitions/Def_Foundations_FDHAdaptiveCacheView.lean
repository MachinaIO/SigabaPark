import Definitions.Def_Foundations_FDHAdaptiveSlot
import Definitions.Def_Foundations_FDHTargetEmbedding

/-! # Observational equivalence of preimage caches at an adaptive FDH pivot
A newly sampled root may occupy either end of the preexisting table when
the message was fresh. Every later adaptive signing and hash query and
both final query logs agree in law. -/
namespace Foundations.FDHAdaptiveCacheView
open SigabaNeo Cslib ROM FDHROM FDHTargetEmbedding FDHAdaptiveSlot
def Same (s t : State) := (∀ m,s.table.lookup m=t.table.lookup m) ∧
  s.schemeLog=t.schemeLog ∧ s.publicLog=t.publicLog

theorem recorded (s t : State) (eq : Same s t) (b : Bool) (m : Word) :
    Same (record b s m) (record b t m) := by
  rcases eq with ⟨look,sc,pu⟩
  cases b <;> simp [record,Same,look,sc,pu]

theorem added (s t : State) (eq : Same s t) (m x : Word) :
    Same (program s m x) (program t m x) := by
  obtain ⟨look,sc,pu⟩ := eq
  refine ⟨?_,sc,pu⟩
  intro w
  simp [program,List.lookup,look]

theorem frontBack (s : State) (m x : Word) (fresh : s.table.lookup m=none) :
    Same (program s m x) (seeded s m x) := by
  refine ⟨?_,rfl,rfl⟩
  intro w
  by_cases eq : w=m
  · subst w;simp [program,seeded,List.lookup,List.lookup_append,fresh]
  · cases h : s.table.lookup w <;> simp [program,seeded,List.lookup,List.lookup_append,eq,h,beq_eq_false_iff_ne.mpr eq]

def draw (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (q : Fin 2 × Word)
    (s : State) (x : Word) : Word × State :=
  if isPublic q then
    Prod.map (fun a => if q.2.length≤h.maxInput then f a else []) id (supply h (true,q.2) s x)
  else if allowed q.2 && decide (q.2.length≤h.maxInput) then supply h (false,q.2) s x
  else ([],s)

theorem drawLaw (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (q : Fin 2 × Word) (s : State) :
    (uniformWord h.outLen).map (draw h allowed f q s)=simulated h allowed f q s := by
  unfold draw simulated
  split
  · rw [←show (uniformWord h.outLen).map (supply h (true,q.2) s)=hash h true q.2 s from sampled ..,PMF.map_comp]
    rfl
  · split
    · exact sampled ..
    · exact PMF.map_const ..

theorem supplySame (h : ROM.Params) (b : Bool) (q x : Word) (s t : State) (eq : Same s t) :
    (supply h (b,q) s x).1=(supply h (b,q) t x).1 ∧ Same (supply h (b,q) s x).2 (supply h (b,q) t x).2 := by
  by_cases fit : q.length≤h.maxInput
  · cases hs : s.table.lookup q <;> simp [supply,fit,hs,←eq.1 q,recorded _ _ eq,added _ _ (recorded _ _ eq b q) q x]
  · simp [supply,fit,recorded _ _ eq]

theorem drawSame (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (q : Fin 2 × Word) (x : Word) (s t : State) (eq : Same s t) :
    (draw h allowed f q s x).1=(draw h allowed f q t x).1 ∧
      Same (draw h allowed f q s x).2 (draw h allowed f q t x).2 := by
  have pub := supplySame h true q.2 x s t eq
  have priv := supplySame h false q.2 x s t eq
  unfold draw
  split
  · simpa [Prod.map,pub.1,pub.2]
  · split
    · exact priv
    · exact ⟨rfl,eq⟩

theorem continuation {α β : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : ProbOracleComp (fun _ : Fin 2 × Word => Word) α) (score : α × State → β)
    (respect : ∀ a s t,Same s t → score (a,s)=score (a,t)) (s t : State) (eq : Same s t) :
    (ProbOracleComp.runWith (simulated h allowed f) C s).map score =
    (ProbOracleComp.runWith (simulated h allowed f) C t).map score := by
  induction C generalizing s t with
  | pure a => simpa [ProbOracleComp.runWith_pure,respect _ _ _ eq]
  | liftBind q k ih =>
    cases q with
    | inl b =>
      change (((ProbComp.unifOracle b).map (fun z => (z,s))).bind _).map score=_
      change _=(((ProbComp.unifOracle b).map (fun z => (z,t))).bind _).map score
      simp only [PMF.bind_map,PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun z => ih z s t eq)
    | inr q =>
      change ((simulated h allowed f q s).bind _).map score=((simulated h allowed f q t).bind _).map score
      rw [←drawLaw,←drawLaw]
      simp only [PMF.bind_map,PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext x
      obtain ⟨same,next⟩ := drawSame h allowed f q x s t eq
      dsimp only [Function.comp_apply]
      rw [same]
      apply ih _ _ _ next
end Foundations.FDHAdaptiveCacheView
