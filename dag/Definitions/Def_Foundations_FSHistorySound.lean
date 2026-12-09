import Definitions.Def_Foundations_FSSavedRows
import Definitions.Def_Foundations_FiatShamirROMVerifierLaw

/-! # The first fresh hash frame for a winning native Fiat–Shamir proof
Every cache entry in a supported history was present in the initial cache or
introduced at an in-domain, previously unqueried point of that history. The
last verifier lookup pins the accepted response to the same point and challenge. -/
namespace Foundations.FSHistorySound
open SigabaNeo Cslib ROM FSSavedRun FiatShamirROMSound

abbrev Candidate := Option (Word × Word × Word × Word)
abbrev Hist := History Port ROM.State Candidate
abbrev Oracle := Port → StateT ROM.State PMF Word
def fresh (h : ROM.Params) (q : Port) (s : ROM.State) :=
  decide (q.2.length ≤ h.maxInput) && (s.table.lookup q.2).isNone
def install (q : Port) (s : ROM.State) (c : Word) := program (record true s q.2) q.2 c
noncomputable def O (h : ROM.Params) : Oracle := fun q => ROM.hash h true q.2

theorem draw (h : ROM.Params) (q : Port) (s : ROM.State) (f : fresh h q s=true) :
    O h q s = (uniformWord h.outLen).map fun c => (c,install q s c) := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at f
  exact hash_fresh h true q.2 s f.1 f.2

theorem origin {α} (h : ROM.Params) (P : Split.Prog Port Word α) (s : ROM.State)
    (r : History Port ROM.State α) (hr : r ∈ (walk (O h) P s).support)
    (u c : Word) (mem : (u,c) ∈ r.1.2.table) :
    (u,c) ∈ s.table ∨ ∃ fr ∈ r.2, fr.1.1.2=u ∧ fr.2=c ∧ fresh h fr.1.1 fr.1.2.1=true := by
  induction P using PFunctor.FreeM.recOn generalizing s r with
  | pure x =>
    rw [walk,PMF.mem_support_pure_iff] at hr
    subst r; exact Or.inl mem
  | liftBind q k ih =>
    cases q with
    | inl n =>
      obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp hr
      exact ih a s r ha mem
    | inr q =>
      obtain ⟨a,ha,hrest⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hrest
      rcases ih a.1 a.2 v hv mem with old | ⟨fr,hm,hw⟩
      · by_cases good : q.2.length ≤ h.maxInput
        · cases e : s.table.lookup q.2 with
          | none =>
            rw [O,hash_fresh _ _ _ _ good e] at ha
            obtain ⟨d,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
            rcases List.mem_cons.mp old with eq | old
            · cases eq
              exact Or.inr ⟨_,List.mem_cons_self ..,rfl,rfl,by simp [fresh,good,e]⟩
            · exact Or.inl old
          | some d =>
            rw [O,hash_hit _ _ _ _ _ good e,PMF.mem_support_pure_iff] at ha
            subst a; exact Or.inl old
        · simp [O,ROM.hash,good] at ha
          subst a
          exact Or.inl old
      · exact Or.inr ⟨fr,List.mem_cons_of_mem _ hm,hw⟩

theorem length_le {Q σ α} (O : Q → StateT σ PMF Word) {P : Split.Prog Q Word α} {n : ℕ}
    (bound : P.IsQueryBounded n) (s : σ) (r : History Q σ α) (mem : r ∈ (walk O P s).support) :
    r.2.length ≤ n := by
  induction bound generalizing s r with
  | pure x n =>
    change r ∈ (PMF.pure ((x,s),[])).support at mem
    rw [PMF.mem_support_pure_iff] at mem
    subst r; simp
  | liftBind q k n _ ih =>
    cases q with
    | inl m =>
      obtain ⟨a,_,h⟩ := (PMF.mem_support_bind_iff ..).mp mem
      simpa using ih a s r h
    | inr q =>
      obtain ⟨a,_,h⟩ := (PMF.mem_support_bind_iff ..).mp mem
      obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      exact Nat.succ_le_succ (ih a.1 a.2 r hr)

theorem member (h : ROM.Params) (A : Machine 1) (input : Word) (r : Candidate × ROM.State)
    (mem : r ∈ (execution h A input).support) {y t z c : Word}
    (form : r.1=some (y,t,z,c)) (valid : (encodeTuple [y,t]).length ≤ h.maxInput) :
    (encodeTuple [y,t],c) ∈ r.2.table := by
  simp only [execution,client,ProbOracleComp.runWith_bind,PMF.mem_support_bind_iff] at mem
  obtain ⟨a,_,ha⟩ := mem
  split at ha
  · rw [ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff] at ha
    subst r; contradiction
  · rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query] at ha
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    cases form
    exact hash_member h true _ _ valid _ hv

end Foundations.FSHistorySound
