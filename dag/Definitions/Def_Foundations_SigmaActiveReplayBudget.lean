import Definitions.Def_Foundations_SigmaActivePhase

/-! # Source-transition budget for the planted active reduction
A successful snapshot stores a suffix of the very same private tape. Probing
and two continuations together consume at most twice the original source clock;
this counts transitions of the original adversary. -/
namespace Foundations.SigmaActiveReplayBudget
open SigabaNeo Cslib Turing StopSim SigmaNativeProbeCapture SigmaNativeFinalResume
abbrev Word := List Bool
theorem suffix (A : Machine 5) (x bits : Word) (cfg : SigmaActiveTick.Cfg A x)
    (O : Fin 2 × Word → StateT (List (Option Word)) PMF Word) (t : List (Option Word))
    (s : Saved A) (u : List (Option Word))
    (mem : (some s,u)∈(ProbOracleComp.runWith O (scan A x bits cfg) t).support) :
    ∃ front, front≠[] ∧ bits=front++s.bits := by
  induction bits generalizing cfg t with
  | nil => simp [scan,ProbOracleComp.runWith_pure] at mem
  | cons bit bits ih =>
    simp only [scan] at mem
    cases hc : cfg.tapes.state with
    | none => simp [hc,ProbOracleComp.runWith_pure] at mem
    | some q =>
      simp only [hc] at mem
      have extend (h : ∃ front : Word,front≠[] ∧ bits=front++s.bits) :
          ∃ pre : Word,pre≠[] ∧ bit::bits=pre++s.bits := by
        obtain ⟨pre,_,e⟩ := h
        exact (⟨bit::pre,by simp,by rw [e];rfl⟩ : ∃ pre : Word,pre≠[] ∧ bit::bits=pre++s.bits)
      cases he : stepO A.machine cfg q bit with
      | inl c => exact extend (ih c t (by simpa only [he] using mem))
      | inr pair =>
        obtain ⟨⟨op,w⟩,recv⟩ := pair
        simp only [he] at mem
        split at mem
        next =>
          simp only [ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff,Prod.mk.injEq,Option.some.injEq] at mem
          rw [mem.1]
          exact ⟨[bit],by simp,rfl⟩
        next =>
          split at mem
          next =>
            rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.mem_support_bind_iff] at mem
            obtain ⟨z,_,hz⟩ := mem
            exact extend (ih _ _ hz)
          next => exact extend (ih _ _ mem)

theorem twice (A : Machine 5) (x : Word) (O : Fin 2 × Word → StateT (List (Option Word)) PMF Word)
    (s : Saved A) (atBegin : some s∈(sampled A x O).support) :
    ∃ bits pre : Word, bits∈(uniformWord A.time).support ∧ bits=pre++s.bits ∧
      pre≠[] ∧ pre.length+2*s.bits.length≤2*A.time := by
  obtain ⟨bits,hb,hm⟩ := (PMF.mem_support_bind_iff ..).mp atBegin
  obtain ⟨v,hv,he⟩ := (PMF.mem_support_map_iff ..).mp hm
  obtain ⟨_,t⟩ := v
  dsimp only at he
  subst_vars
  obtain ⟨pre,hpre,eq⟩ := suffix A x bits _ O [] s t hv
  refine ⟨bits,pre,hb,eq,hpre,?_⟩
  have width := BitString.length_of_mem_support_uniformList hb
  rw [eq,List.length_append] at width
  omega
end Foundations.SigmaActiveReplayBudget
