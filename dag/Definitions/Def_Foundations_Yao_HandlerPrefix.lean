import Definitions.Def_Foundations_Yao_HandlerLocal

/-! The public host reads append their framed responses after the private
one-shot flag. The following stage receives an empty answer tape. -/

namespace Foundations.Yao.HandlerPrefix
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine EtMR HostPoint HostBatch

def layout (M : Machine) (q es : List Bool) : Store (nT M) := Inline.layout q [] es

def ports (M : Machine) : Fin 6 ↪ Fin (nT M) :=
  (Equiv.swap (1 : Fin 6) 2).toEmbedding.trans (Fin.castLEEmb (by unfold nT; omega))

theorem project (M : Machine) (q es : List Bool) :
    (fun i => layout M q es (ports M i)) = base q es [] := by
  funext i; fin_cases i <;> rfl

theorem replace (M : Machine) (q old new : List Bool) :
    embedF (ports M) (layout M q old) (base q new []) = layout M q new := by
  funext j
  rcases embedF_cases (ports M) (layout M q old) (base q new []) j with ⟨hn,he⟩ | ⟨i,rfl,he⟩
  · rw [he]
    have hj : j.val ≠ 2 := by
      intro h
      have heq : j = ports M 1 := Fin.ext h
      rw [heq,MultiTapeTM.partialInv_embed] at hn
      contradiction
    simp [layout,Inline.layout,hj]
  · rw [he]
    exact (congrFun (project M q new) i).symm

theorem supp_effects {zs : List (List Bool)} {l : ℕ} {q es : List Bool} {s : Store 6}
    (h : Supp (HostBatch.effects l zs (base q es [])) s) :
    ∃ t, s = base q t [] ∧ t.length ≤ es.length + zs.length*(2*l+1) := by
  induction zs generalizing es with
  | nil =>
    refine ⟨es,supp_pure h,?_⟩
    simp
  | cons z zs ih =>
    obtain ⟨m,hm,ht⟩ := supp_bind h
    obtain ⟨w,_,rfl⟩ := supp_map hm
    rw [HostBatch.append_base] at ht
    obtain ⟨t,he,hlen⟩ := ih ht
    refine ⟨t,he,?_⟩
    simp only [List.length_append,MultiTapeTM.length_frame] at hlen
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have := List.length_take_le l w
    omega

def prog (M : Machine) (l : ℕ) (zs : List (List Bool)) (q es : List Bool) :=
  (embedF (ports M) (layout M q es)) <$> HostBatch.effects l zs (base q es [])

noncomputable def machine (M : Machine) (l B : ℕ) (zs : List (List Bool)) :=
  (batch l B zs).machine.extendTapes (ports M)

theorem runs (M : Machine) (l B : ℕ) (zs : List (List Bool)) (q es : List Bool)
    (hq : q.length ≤ B) (he : es.length ≤ B) :
    SRuns (machine M l B zs) (batch l B zs).time (fun s => s = layout M q es)
      (fun _ => prog M l zs q es) := by
  intro s hs
  subst s
  have hh := HostBatch.runs l zs B (base q es []) ⟨q,es,[],rfl,hq,he,by simp⟩
  rw [← project M q es] at hh
  have ht := MultiTapePTM.RunsWords.extendTapes (ws₀ := layout M q es) (ports M) hh
  rw [project] at ht
  exact ht.of_map _ id (fun _ => [])

theorem supp_prog {M : Machine} {l : ℕ} {zs : List (List Bool)} {q es : List Bool}
    {s : Store (nT M)} (h : Supp (prog M l zs q es) s) :
    ∃ t, s = layout M q t ∧ t.length ≤ es.length + zs.length*(2*l+1) := by
  obtain ⟨s₀,hs₀,rfl⟩ := supp_map h
  obtain ⟨t,rfl,hl⟩ := supp_effects hs₀
  exact ⟨t,replace ..,hl⟩

theorem law (M : Machine) (ι g l : ℕ) (q es : List Bool) (h : List Bool → List Bool) (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle (ι+3) (fun z => PMF.pure (h z)))
      (prog M l (points ι g) q es) u =
      PMF.pure (layout M q (es ++ HostBatch.reply h l (points ι g)),u) := by
  rw [prog,ProbOracleComp.runWith_map,HostBatch.pure_effects _ _ _ _ (point_width ι g),PMF.pure_map]
  simp [replace]

end Foundations.Yao.HandlerPrefix
