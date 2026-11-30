import Definitions.Def_Foundations_MerkleIndexedGame

/-! # Fixed-transcript masses in adaptive Merkle signing

For any completed signing log only the oracle answers at prefixes of that
log affect its probability. This allows a different coupling of finite key
tables for each transcript without giving the attacker future requests. -/
namespace Foundations.MerkleTranscriptAtom
open Cslib IndexedSignatureTree MerkleTreeOracle MerkleTreePlantedNode MerkleIndexedForger
variable {I K S W C α : Type} [DecidableEq I]

noncomputable def logger (f : Log I W → W × List I → PathSig K C) (q : W × List I) (past : Log I W) :=
  PMF.pure (f past q,past++[(q.2,q.1)])

theorem prefixLog (f : Log I W → W × List I → PathSig K C) (A : ProbOracleComp (SignReply I W K C) α)
    (past : Log I W) (out : α) (log : Log I W) (h : (out,log)∈(ProbOracleComp.runWith (logger f) A past).support) :
    ∃ rest,log=past++rest := by
  apply ProbOracleComp.runWith_invariant (logger f) (fun u => ∃ tail,u=past++tail) _ A past ⟨[],by simp⟩ out log h
  rintro q l ⟨r,rfl⟩ y t ht
  simp [logger] at ht
  exact ⟨r++[(q.2,q.1)],by simp [ht.2,List.append_assoc]⟩

theorem atom (f g : Log I W → W × List I → PathSig K C) (A : ProbOracleComp (SignReply I W K C) α)
    (log : Log I W) (same : ∀ l q rest,log=l++[(q.2,q.1)]++rest → f l q=g l q)
    (out : α) (past : Log I W) :
    (ProbOracleComp.runWith (logger f) A past) (out,log) =
      (ProbOracleComp.runWith (logger g) A past) (out,log) := by
  induction A using ProbOracleComp.induction generalizing past with
  | pure => simp [ProbOracleComp.runWith_pure]
  | sample_bind n k ih =>
    simp only [ProbOracleComp.runWith_sample_bind,PMF.bind_apply,ih]
  | query_bind q k ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,logger,PMF.pure_bind]
    by_cases h : ∃ r,log=past++[(q.2,q.1)]++r
    · obtain ⟨r,hr⟩ := h
      rw [same past q r hr];exact ih _ _
    · have zero (f' : Log I W → W × List I → PathSig K C) (a : PathSig K C) :
          (ProbOracleComp.runWith (logger f') (k a) (past++[(q.2,q.1)])) (out,log) = 0 := by
        by_contra hn
        exact h (prefixLog f' (k a) _ out log hn)
      rw [zero f,zero g]

theorem path_agrees (a b : Node I → K × S) (serial : K → W) (sign : S → I → W → C) (m : W) :
    ∀ (v p : List I), (∀ u∈touched v p,a u=b u) →
      signPath a serial sign m v p = signPath b serial sign m v p
  | _,[],_ => rfl
  | v,[i],h => by simp [signPath,h v (by simp [touched])]
  | v,i::j::r,h => by
    have tail := path_agrees a b serial sign m (v++[i]) (j::r) (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [signPath,tail,h v (by simp [touched]),h (v++[i]) (by simp [touched])]

def bySlot (keys : ℕ → K × S) (serial : K → W) (sign : S → I → W → C)
    (past : Log I W) (q : W × List I) :=
  signPath (fun v => keys ((order (past++[(q.2,q.1)])).idxOf v)) serial sign q.1 [] q.2

def byNode (keys : Node I → K × S) (serial : K → W) (sign : S → I → W → C)
    (_ : Log I W) (q : W × List I) := signPath keys serial sign q.1 [] q.2

theorem pathAtom (keys : ℕ → K × S) (tree : Node I → K × S) (serial : K → W) (sign : S → I → W → C)
    (A : ProbOracleComp (SignReply I W K C) α) (log : Log I W)
    (agree : ∀ u∈order log, keys ((order log).idxOf u)=tree u) (out : α) :
    (ProbOracleComp.runWith (logger (bySlot keys serial sign)) A []) (out,log) =
      (ProbOracleComp.runWith (logger (byNode tree serial sign)) A []) (out,log) := by
  apply atom
  rintro l ⟨m,p⟩ rest rfl
  apply path_agrees
  intro u hu
  have mem : u∈visited (l++[(p,m)]) := by simp [visited,hu]
  have he := stable (l++[(p,m)]) rest u mem
  rw [← he]
  apply agree
  simp [order,hu]

end Foundations.MerkleTranscriptAtom
