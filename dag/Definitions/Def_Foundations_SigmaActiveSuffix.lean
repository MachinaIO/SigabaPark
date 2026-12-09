import Definitions.Def_Foundations_SigmaActiveVerdict
/-! # Sampling the impersonation challenge before the suffix
Every original verifier request has the same observable effect. Once opened,
the slot keeps its commitment and sampled challenge through any later request. -/
namespace Foundations.SigmaActiveSuffix
open SigabaNeo Cslib Turing SchnorrID SigmaNativeFinalResume SigmaActiveFiveGame SigmaActiveVerdict
open SigmaActiveFrozen (next execute)
abbrev W := List Bool

private theorem locked {h : ℕ} (check : Check h) (t : W) (c : Chal h) (r : Option W) (q : Q) :
    (next List.ofFn check c q ⟨some (t,c),r⟩).2.opened=some (t,c) := by
  cases z : finZ q.2 <;> by_cases ch : q.1=4 <;> cases r <;> simp [next,ch,z]

private theorem empty {h : ℕ} (check : Check h) (c : Chal h) (q : Q) (no : q.1≠3) :
    next List.ofFn check c q {}=([],{}) := by
  by_cases ch : q.1=4 <;> simp [next,no,ch]

noncomputable def run {X : Type} (d : ID.Params) (I : Impl ID.sig) (vk sk : W) (P : OracleComp Raw X) (s : ID.GameState) :=
  ((OracleComp.interpret (m:=StateT ID.GameState PMF) (active d I vk sk) P).run s).map (fun a => a.2.won)

theorem pending {X : Type} (d : ID.Params) (I : Impl ID.sig) (vk sk : W) {h : ℕ} (keep : W → W)
    (check : Check h) (G : W → W → W → Prop) (laws : IDDirectBridge.Laws d I h vk keep G)
    (law : ∀ t c z,check t c z=true ↔ G t (List.ofFn c) z) (P : OracleComp Raw X)
    (t : W) (c : Chal h) (s : Session (Chal h)) (op : s.opened=some (t,c)) :
    run d I vk sk P (state keep check s)=PMF.pure (scored check (execute List.ofFn check c P s).2) := by
  induction P using OracleComp.induction generalizing s with
  | pure a => simp [run,execute,OracleComp.interpret_pure,score];rfl
  | query_bind q k ih =>
    obtain ⟨o,r⟩ := s
    dsimp only at op
    subst o
    let v := next List.ofFn check c q ⟨some (t,c),r⟩
    have step := occupied d I vk sk keep check G laws law q t c r
    unfold run
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind,PMF.map_bind]
    rw [show (active d I vk sk q).run (state keep check ⟨some (t,c),r⟩)=PMF.pure (v.1,state keep check v.2) from step,PMF.pure_bind]
    exact ih v.1 v.2 (locked check t c r q)

theorem fresh {X : Type} (d : ID.Params) (I : Impl ID.sig) (vk sk : W) {h : ℕ} (keep : W → W)
    (check : Check h) (G : W → W → W → Prop) (laws : IDDirectBridge.Laws d I h vk keep G)
    (law : ∀ t c z,check t c z=true ↔ G t (List.ofFn c) z) (P : OracleComp Raw X) :
    run d I vk sk P SigmaActivePhase.after=(Probability.PMF.uniformOfFintype (Chal h)).map
      (fun c => scored check (execute List.ofFn check c P {}).2) := by
  induction P using OracleComp.induction with
  | pure a =>
    change (PMF.pure (a,SigmaActivePhase.after)).map (fun z => z.2.won)=(Probability.PMF.uniformOfFintype (Chal h)).map (fun _ => false)
    rw [PMF.pure_map];exact (PMF.map_const ..).symm
  | query_bind q k ih =>
    unfold run
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind,PMF.map_bind]
    obtain ⟨j,w⟩ := q
    by_cases hit : j=3
    · subst j
      rw [show (active d I vk sk (3,w)).run SigmaActivePhase.after=_ from first d I vk sk keep check G laws w,PMF.bind_map]
      rw [←PMF.bind_pure_comp]
      apply congrArg (PMF.bind _);funext c
      exact pending d I vk sk keep check G laws law (k (encodeTuple [unary 0,List.ofFn c])) w c ⟨some (w,c),none⟩ rfl
    · rw [show (active d I vk sk (j,w)).run SigmaActivePhase.after=_ from unopened d I vk sk _ hit,PMF.pure_bind]
      apply (ih []).trans
      apply congrArg (fun g => PMF.map g (Probability.PMF.uniformOfFintype (Chal h)))
      funext c
      change _=scored check (execute List.ofFn check c (k (next List.ofFn check c (j,w) {}).1)
        (next List.ofFn check c (j,w) {}).2).2
      rw [empty check c (j,w) hit]

end Foundations.SigmaActiveSuffix
