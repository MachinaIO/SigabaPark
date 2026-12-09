import Definitions.Def_Foundations_FSCCABatchResume

/-! # Origin of every stored coordinate at the first legal parallel-CCA batch
For each supported halted prefix, a coordinate and value already present at the
batch either came from the initial ROM, were written by a supported challenge
encryption at an actual saved frame, or were returned at an eligible public
hash frame. Invalid decryptions, hits and oversized requests preserve origins. -/
namespace Foundations.FSBatchCoordinateOrigin
open SigabaNeo Cslib ROM FSCCASaved FSElGamalPublicBatch FSCCABatchResume FiatShamirROMParallelCCA
variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word)
def publicAt (x c : Word) (fr : Fr) : Prop :=
  fresh h fr.1.1 fr.1.2.1=true ∧ fr.1.1.2=x ∧ fr.2=c
def privateAt (x c : Word) (fr : Fr) : Prop :=
  fr.1.1.1=0 ∧ ∃ r∈(ROMPKE.encryptQuery h p I true b pk fr.1.1.2
    (fr.1.2.1.1.challenges,fr.1.2.1.1.oracle)).support,
    r.1=fr.2 ∧ r.2.2.table.lookup x=some c ∧ fr.1.2.1.1.oracle.table.lookup x≠some c

theorem write (q : Query) (s : Session) (k : Word → Prog Word) (r : Word × Session) (x c : Word)
    (pre : capture q (s,none)=none)
    (mem : r∈(handler h p I b pk FSCCAPublicReplay.dummy q s).support)
    (hit : r.2.oracle.table.lookup x=some c) :
    s.oracle.table.lookup x=some c ∨ publicAt h x c ((q,(s,none),k),r.1) ∨
      privateAt h p I b pk x c ((q,(s,none),k),r.1) := by
  by_cases old : s.oracle.table.lookup x=some c
  · exact Or.inl old
  apply Or.inr
  by_cases enc : q.1=0
  · simp only [handler,if_pos enc] at mem
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
    exact Or.inr ⟨enc,v,hv,rfl,hit,old⟩
  by_cases dec : q.1=1
  · have no : legal s q.2=none := by simpa [capture,dec] using pre
    simp [handler,enc,dec,no] at mem
    subst r
    exact False.elim (old hit)
  simp only [handler,if_neg enc,if_neg dec] at mem
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  by_cases fit : q.2.length≤h.maxInput
  · cases e : s.oracle.table.lookup q.2 with
    | some d =>
      rw [hash_hit _ _ _ _ _ fit e] at hv
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
      exact False.elim (old hit)
    | none =>
      rw [hash_fresh _ _ _ _ fit e] at hv
      obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
      by_cases same : q.2=x
      · subst x
        have val : z=c := by simpa [program,List.lookup] using hit
        exact Or.inl ⟨by simp [fresh,enc,dec,fit,e],rfl,val⟩
      · apply False.elim;apply old
        have neq : (x==q.2)=false := beq_eq_false_iff_ne.mpr (Ne.symm same)
        simpa [program,List.lookup,neq,record] using hit
  · simp [ROM.hash,fit] at hv
    subst v
    exact False.elim (old hit)

theorem origin (P : Prog Word) (s : Session) (xs : List Word) (t : Session) (k : Word → Prog Word)
    (fs : Frames Word) (x c : Word)
    (mem : (Sum.inr (xs,t,k),fs)∈(pause h p I b pk P s).support)
    (hit : t.oracle.table.lookup x=some c) :
    s.oracle.table.lookup x=some c ∨ ∃ fr∈fs,publicAt h x c fr ∨ privateAt h p I b pk x c fr := by
  induction P using PFunctor.FreeM.recOn generalizing s fs with
  | pure v => simp [pause] at mem
  | liftBind op cont ih =>
    cases op with
    | inl n =>
      rw [pause] at mem
      obtain ⟨v,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp mem
      exact ih v s fs hr
    | inr q =>
      rw [pause] at mem
      cases eq : capture q (s,none) with
      | some a =>
        simp [eq] at mem
        obtain ⟨⟨_,rfl,_⟩,_⟩ := mem
        exact Or.inl hit
      | none =>
        simp only [eq] at mem
        obtain ⟨r,hr,hm⟩ := (PMF.mem_support_bind_iff ..).mp mem
        obtain ⟨⟨z,rest⟩,hs,he⟩ := (PMF.mem_support_map_iff ..).mp hm
        cases he
        rcases ih r.1 r.2 rest hs with old | ⟨fr,inside,w⟩
        · rcases write h p I b pk q s cont r x c eq hr old with old | w
          · exact Or.inl old
          · exact Or.inr ⟨_,List.mem_cons_self ..,w⟩
        · exact Or.inr ⟨fr,List.mem_cons_of_mem _ inside,w⟩
end Foundations.FSBatchCoordinateOrigin
