import Definitions.Def_Foundations_SigChallengeIDExtraction

/-! # Freshness of the extracted challenge after an entire adaptive run

The probing-phase challenge history overapproximates the messages signed
by the prover. Every pending impersonation row and the saved successful
response retain a fresh challenge whenever the replay flag is clear.
-/
namespace Foundations.SigChallengeIDFreshWitness
open SigabaNeo Cslib MACChallengeIDTrace SigChallengeIDExtraction

def Safe (n : ℕ) (t : Trace) (c : W) := t.game.impersonating=true ∧ (t.replay=false → c∉t.past) ∧ c.length=n
def Inv (n : ℕ) (s : State) := (∀ c, some (c,true) ∈ s.1.game.verifiers → Safe n s.1 c) ∧
  ∀ c z, s.2=some (c,z) → Safe n s.1 c

private theorem phase (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (vk sk : W)
    (op : Fin 6) (req : W) (s : ID.GameState) (x : W × ID.GameState)
    (hx : x ∈ (ID.oracle p I atk vk sk (op,req) s).support) (h : s.impersonating=true) :
    x.2.impersonating=true := by
  fin_cases op <;> simp (config:={decide:=true}) only [ID.oracle,Prod.fst,Prod.snd,ite_true,ite_false] at hx
  all_goals repeat' split at hx
  all_goals first
    | obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  all_goals first | exact h | rfl

private theorem origin (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (vk sk : W)
    (n : ℕ) (unif : ∀ v t, ID.verify1 p I v t=(uniformWord n).map (fun c => (c,c)))
    (op : Fin 6) (req : W) (s : ID.GameState) (x : W × ID.GameState)
    (hx : x ∈ (ID.oracle p I atk vk sk (op,req) s).support)
    (c : W) (mem : some (c,true) ∈ x.2.verifiers) :
    some (c,true) ∈ s.verifiers ∨ (op=4 ∧ s.impersonating=true ∧ ID.mayOpenVerifier atk s=true ∧
      second x.1=c ∧ c.length=n) := by
  fin_cases op <;> simp (config:={decide:=true}) only [ID.oracle,Prod.fst,Prod.snd,ite_true,ite_false,unif,PMF.map_comp] at hx
  all_goals repeat' split at hx
  all_goals first
    | obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  all_goals try exact Or.inl mem
  all_goals first
    | rcases List.mem_or_eq_of_mem_set mem with h|h; exact Or.inl h; contradiction
    | change some (c,true) ∈ s.verifiers ++ [some (_,s.impersonating)] at mem
      rcases List.mem_append.mp mem with h|h
      · exact Or.inl h
      · simp only [List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at h
        exact Or.inr ⟨rfl,h.2.symm,by assumption,(second_pair ..).trans h.1.symm,h.1 ▸ BitString.length_of_mem_support_uniformList hr⟩

private theorem pend_mem (req : W) (s : ID.GameState) (c z : W) (h : pending req s=some (c,z)) :
    some (c,true) ∈ s.verifiers := by
  unfold pending at h
  cases e : decodeArgs 2 req with
  | none => simp [e] at h
  | some xs =>
    rcases xs with _|⟨idx,_|⟨v,_|⟨w,ws⟩⟩⟩ <;> simp [e] at h
    cases hi : ID.decodeIndex idx with
    | none => simp [hi] at h
    | some i =>
      cases hh : s.verifiers[i]? with
      | none => simp [hi,hh] at h
      | some y =>
        cases y with
        | none => simp [hi,hh] at h
        | some y =>
          rcases y with ⟨a,b⟩;cases b <;> simp [hi,hh] at h
          exact h.1 ▸ List.mem_of_getElem? hh

theorem fresh_run (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (vk sk inp : W)
    (n : ℕ) (unif : ∀ v t, ID.verify1 p I v t=(uniformWord n).map (fun c => (c,c)))
    (A : Machine atk.channels.length) :
    ∀ x ∈ (A.runWith (SigChallengeIDExtraction.oracle p I atk vk sk) inp (({} : Trace),none)).support, Inv n x.2 := by
  apply Split.support_runWith_inv _ (Inv n) _ _ _ (by simp [Inv])
  intro q s hs x hx
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  let op := atk.channels.get q.1
  let t := record atk op q.2 r.1 s.1 r.2
  have carry (c : W) (safe : Safe n s.1 c) : Safe n t c := by
    refine ⟨phase p I atk vk sk _ _ _ r hr safe.1,?_,safe.2.2⟩
    intro replay
    have prev : s.1.replay=false := (Bool.or_eq_false_iff.mp replay).1
    simpa [t,record,safe.1] using safe.2.1 prev
  constructor
  · intro c hc
    rcases origin p I atk vk sk n unif op q.2 _ r hr c hc with h|⟨ho,hi,may,eq,len⟩
    · exact carry c (hs.1 _ h)
    · refine ⟨phase p I atk vk sk _ _ _ r hr hi,?_,len⟩
      intro off
      have no := (Bool.or_eq_false_iff.mp off).2
      change decide (_ ∧ _ ∧ _ ∧ _) = false at no
      have hh : atk.channels.get q.1=4 := ho
      have nf : c ∉ s.1.past := by
        intro hc; exact (of_decide_eq_false no) ⟨hh,hi,may,eq ▸ hc⟩
      change c ∉ t.past
      simpa [t,record,hi] using nf
  · intro c z eq
    change capture s r.2 q.2=some (c,z) at eq
    unfold capture at eq
    split at eq
    · exact carry c (hs.1 c (pend_mem _ _ _ _ eq))
    · exact carry c (hs.2 _ _ eq)

end Foundations.SigChallengeIDFreshWitness
