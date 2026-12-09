import Definitions.Def_Foundations_MerkleIndexCache

/-! # Indexed requests actually forwarded by a planted Merkle path

For each external query, record its index and message. The public-key
certificates forwarded by the path simulator and its final signature request
are exactly those charged to the guessed visit. Extending the history leaves
the responsible node and its already assigned child public keys unchanged. -/
namespace Foundations.MerkleSlotRequests
open Cslib IndexedSignatureTree MerkleTreeOracle MerkleSlotSimulation
variable {I W K S C : Type} [DecidableEq I]

def entries (pk : Node I → K) (serial : K → W) (m : W) : List I → List I → List (Node I × I × W)
  | _,[] => []
  | v,[i] => [(v,i,m)]
  | v,i::j::rest => (v,i,serial (pk (v++[i])))::entries pk serial m (v++[i]) (j::rest)

def selected (g : ℕ) (seen : Visits I) (xs : List (Node I × I × W)) :=
  xs.filterMap fun e => if seen.idxOf e.1 = g then some e.2 else none

def logged (sign : S → I → W → C) (sk : S) (q : I × W) (l : List (I × W)) :=
  (sign sk q.1 q.2,l++[q])

theorem issueLaw (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (seen : Visits I)
    (sign : S → I → W → C) (v : Node I) (i : I) (w : W) (l : List (I × W)) :
    ProbOracleComp.runWith (fun q t => PMF.pure (logged sign sk q t)) (issue pool g seen sign v i w) l =
      PMF.pure (sign (paired pool pk sk g seen v).2 i w,
        if seen.idxOf v = g then l++[(i,w)] else l) := by
  by_cases h : seen.idxOf v = g <;>
    simp [issue,paired,h,ProbOracleComp.runWith_query,logged,ProbOracleComp.runWith_pure]

theorem trace (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (seen : Visits I)
    (serial : K → W) (sign : S → I → W → C) (m : W) : ∀ (v p : List I) (l : List (I × W)),
    ProbOracleComp.runWith (fun q t => PMF.pure (logged sign sk q t))
      (path pool pk g seen serial sign m v p) l = PMF.pure
      (signPath (paired pool pk sk g seen) serial sign m v p,
        l ++ selected g seen (entries (publicKey pool pk g seen) serial m v p))
  | _,[],_ => by simp [path,signPath,selected,entries,ProbOracleComp.runWith_pure]
  | v,[i],l => by
    by_cases h : seen.idxOf v = g <;> simp [path,signPath,entries,selected,h,issueLaw pool pk sk,
      ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure]
  | v,i::j::r,l => by
    simp only [path,ProbOracleComp.runWith_bind,issueLaw pool pk sk,PMF.pure_bind,
      trace pool pk sk g seen serial sign m (v++[i]) (j::r),ProbOracleComp.runWith_pure]
    by_cases h : seen.idxOf v = g <;>
      simp [h,entries,selected,signPath,List.append_assoc,visible pool pk sk]

theorem member (pk : Node I → K) (serial : K → W) (m : W) :
    ∀ (base p v : List I) (i : I) (w : W), (v,i,w) ∈ entries pk serial m base p →
      (∃ pre, v=base++pre ∧ p=pre++[i] ∧ w=m) ∨
      (∃ pre tail, v=base++pre ∧ p=pre++i::tail ∧ tail≠[] ∧ w=serial (pk (v++[i]))) 
  | _,[],_,_,_,h => by simp [entries] at h
  | base,[a],v,i,w,h => by
    simp [entries] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact Or.inl ⟨[],by simp,by simp,rfl⟩
  | base,a::b::r,v,i,w,h => by
    simp only [entries,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|h
    · exact Or.inr ⟨[],b::r,by simp,by simp,by simp,rfl⟩
    · rcases member pk serial m (base++[a]) (b::r) v i w h with
        ⟨pre,hv,ht,hw⟩|⟨pre,tail,hv,ht,hn,hw⟩
      · exact Or.inl ⟨a::pre,by simpa [List.append_assoc] using hv,by simp [← ht],hw⟩
      · exact Or.inr ⟨a::pre,tail,by simpa [List.append_assoc] using hv,by simp [← ht],hn,hw⟩

theorem charged (pk : Node I → K) (serial : K → W) (m : W) (p : List I)
    (g : ℕ) (seen : Visits I) (i : I) (w : W)
    (h : (i,w) ∈ selected g seen (entries pk serial m [] p)) :
    ∃ v, seen.idxOf v=g ∧ v ∈ touched [] p ∧
      issued (fun u => (pk u,())) serial [(p,m)] v i w := by
  obtain ⟨⟨v,j,z⟩,he,hs⟩ := List.mem_filterMap.mp h
  by_cases hg : seen.idxOf v=g <;> simp [hg] at hs
  obtain ⟨rfl,rfl⟩ := hs
  refine ⟨v,hg,?_⟩
  rcases member pk serial m [] p v j z he with ⟨a,hv,ht,hw⟩|⟨a,t,hv,ht,hn,hw⟩
  · simp only [List.nil_append] at hv; subst a
    refine ⟨?_,⟨(p,m),by simp,Or.inl ⟨ht,hw.symm⟩⟩⟩
    simpa [ht] using MerkleTreePlantedNode.visits ([] : List I) v j []
  · simp only [List.nil_append] at hv; subst a
    refine ⟨?_,⟨(p,m),by simp,Or.inr ⟨t,hn,ht,hw⟩⟩⟩
    simpa [ht] using MerkleTreePlantedNode.visits ([] : List I) v j t

end Foundations.MerkleSlotRequests
