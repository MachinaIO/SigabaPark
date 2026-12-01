import Definitions.Def_Foundations_ThresholdGSProgrammedTransfer

/-! # Oracle synchronization for the ordinary GS strong-CCA challenger
When every reachable public query returns the value in the challenger's fixed
table, private oracle state may still evolve. The law below covers not only
the adversary's hash calls but all subcalls in ciphertext generation and
validation, and preserves the associated-data blacklist. -/
namespace Foundations.ThresholdGSOracleSynchronization
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdElGamalFull
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G] {S : Type}

def Faithful (H : Word → Word) (K : Word → StateT S PMF Word) (inv : S → Prop) :=
  ∀ x s, inv s → ∀ r ∈ (K x s).support,r.1=H x ∧ inv r.2

theorem hashes {α : Type} (H : Word → Word) (K : Word → StateT S PMF Word) (inv : S → Prop)
    (ok : Faithful H K inv) (P : Hash α) (s : S) (hs : inv s) :
    (ProbOracleComp.runWith K P s).map Prod.fst=evalH H P ∧
      ∀ r ∈ (ProbOracleComp.runWith K P s).support,inv r.2 := by
  induction P using ProbOracleComp.induction generalizing s with
  | pure a => simp [evalH,OracleComp.evalWith,hs]
  | sample_bind n k ih =>
    rw [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    constructor
    · simp only [evalH,OracleComp.evalWith_bind,OracleComp.evalWith,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.eval] at *
      exact congrArg _ (funext fun a => (ih a s hs).1)
    · intro r hr
      obtain ⟨a,_,hm⟩ := (PMF.mem_support_bind_iff ..).mp hr
      exact (ih a s hs).2 _ hm
  | query_bind x k ih =>
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind]
    constructor
    · calc
        _ = (K x s).bind (fun _ => evalH H (k (H x))) := by
          apply Probability.PMF.bind_congr_on_support
          intro y hy
          have h := ok x s hs y hy
          rw [(ih y.1 y.2 h.2).1,h.1]
        _ = _ := by simp [evalH,OracleComp.evalWith,OracleComp.interpret_bind,ProbOracleComp.interpret_query]
    · intro y hy
      obtain ⟨a,ha,hm⟩ := (PMF.mem_support_bind_iff ..).mp hy
      exact (ih a.1 a.2 (ok x s hs a ha).2).2 y hm

theorem adaptive {α : Type} (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word)
    (inv : S → Prop) (ok : Faithful H K inv) (g pk : G) (bit : Bool) (decrypt : G → G)
    (A : ProbOracleComp (Repl G (Option G)) α) (ban : Finset Word) (s : S) (hs : inv s) :
    (ProbOracleComp.runWith (ordinary I K g pk bit decrypt) A (ban,s)).map
        (fun r => (r.1,r.2.1)) =
      ProbOracleComp.runWith (host I H g pk bit none (fun v => pure (some (decrypt v)))) A ban := by
  let O := ordinary I K g pk bit decrypt
  let T := host I H g pk bit none (fun v => pure (some (decrypt v)))
  apply ProbOracleComp.runWith_map_state_of_invariant O T Prod.fst (fun st => inv st.2) _ _ A (ban,s) hs
  · intro z st hi a st' h
    rcases st with ⟨ban,s⟩
    cases z with
    | inl x =>
      obtain ⟨y,hy,e⟩ := (PMF.mem_support_map_iff ..).mp h
      exact (congrArg (fun z => z.2.2) e) ▸ (ok x s hi y hy).2
    | inr z => cases z with
      | inl ms =>
        rcases ms with ⟨m,m',d⟩
        by_cases eq : m.length=m'.length
        · simp only [O,ordinary,eq,ite_true,PMF.mem_support_map_iff] at h
          obtain ⟨y,hy,e⟩ := h
          exact (congrArg (fun z => z.2.2) e) ▸ (hashes H K inv ok _ s hi).2 y hy
        · simp [O,ordinary,eq] at h; exact (congrArg (fun z => z.2.2) h).symm ▸ hi
      | inr cd =>
        rcases cd with ⟨ct,d⟩
        by_cases blocked : d∈ban
        · simp [O,ordinary,blocked] at h;exact (congrArg (fun z => z.2.2) h).symm ▸ hi
        · simp only [O,ordinary,blocked,ite_false,PMF.mem_support_map_iff] at h
          obtain ⟨y,hy,e⟩ := h
          exact (congrArg (fun z => z.2.2) e) ▸ (hashes H K inv ok _ s hi).2 y hy
  · intro z st hi
    rcases st with ⟨ban,s⟩
    cases z with
    | inl x =>
      simp only [O,T,ordinary,host,PMF.map_comp,←PMF.bind_pure_comp,Function.comp_def]
      simp only [PMF.bind_bind,PMF.pure_bind]
      trans (K x s).bind (fun _ => PMF.pure ((H x,ban) : Word × Finset Word))
      · apply Probability.PMF.bind_congr_on_support
        intro a ha;rw [(ok x s hi a ha).1];rfl
      · exact PMF.bind_const ..
    | inr z => cases z with
      | inl ms =>
        rcases ms with ⟨m,m',d⟩
        by_cases eq : m.length=m'.length
        · simp only [O,T,ordinary,host,eq,ite_true,PMF.map_comp]
          rw [←(hashes H K inv ok _ s hi).1,PMF.map_comp];rfl
        · simp [O,T,ordinary,host,eq]
      | inr cd =>
        rcases cd with ⟨ct,d⟩
        by_cases blocked : d∈ban
        · simp [O,T,ordinary,host,blocked]
        · simp only [O,T,ordinary,host,blocked,ite_false,PMF.map_comp]
          rw [←(hashes H K inv ok _ s hi).1,PMF.bind_map,←PMF.bind_pure_comp]
          apply congrArg (PMF.bind _)
          funext y
          rcases y with ⟨ok,t⟩
          cases ok <;> simp [Function.comp_def,evalH,OracleComp.evalWith] <;> exact (PMF.pure_map (fun z : Option G => (z,ban)) (some (decrypt ct.1))).symm

end Foundations.ThresholdGSOracleSynchronization
