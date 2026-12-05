import Definitions.Def_Foundations_OAEPChallengeEmbedding

/-! Couple an adaptive challenge slot with the joint preimage-image pair of
an ordinary TDF instance. Only the image enters the simulated client's
state, while the observation retains the preimage for extraction. -/
namespace Foundations.OAEPWitnessSlot
open SigabaNeo Cslib ROM OAEPGuardedGame
abbrev Pair := Word × Word
abbrev Slot := ℕ ⊕ Pair
def after : Slot → Pair → Slot
  | .inl 0,c => .inr c
  | .inl (n+1),_ => .inl n
  | .inr c,_ => .inr c

noncomputable def draw (μ : PMF Pair) {S : Type} (st : Slot × S) : PMF (Option ℕ × Pair × S) :=
  match st.1 with
  | .inl n => μ.map fun c => (some n,c,st.2)
  | .inr c => PMF.pure (none,c,st.2)

noncomputable def localPort {S : Type} (μ : PMF Pair)
    (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Fin 3 × Word → S → PMF (Word × S)) (q : Fin 3 × Word) (st : Slot × S) :=
  if accept q st.2 then μ.map fun c => (c.2,after st.1 c,save c.2 st.2)
  else (other q st.2).map fun z => (z.1,st.1,z.2)

def tag {S : Type} (x : Word) (s : Option ℕ × Word × S) := (s.1,(x,s.2.1),s.2.2)
noncomputable def externalPort {S : Type} (μ : PMF Pair)
    (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Fin 3 × Word → S → PMF (Word × S)) (q : Fin 3 × Word) (st : Option ℕ × Pair × S) :=
  (OAEPChallengeEmbedding.suppliedPort (μ.map Prod.snd) accept save other q
    (st.1,st.2.1.2,st.2.2)).map fun z => (z.1,tag st.2.1.1 z.2)

theorem one {S : Type} (μ : PMF Pair) (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Fin 3 × Word → S → PMF (Word × S)) (q : Fin 3 × Word) (st : Slot × S) :
    ((localPort μ accept save other q st).bind fun z => (draw μ z.2).map (z.1,·)) =
    (draw μ st).bind (externalPort μ accept save other q) := by
  obtain ⟨s,v⟩ := st
  cases s with
  | inl n => cases n <;> by_cases ok : accept q v <;>
      simp [ok,draw,localPort,externalPort,OAEPChallengeEmbedding.suppliedPort,OAEPChallengeEmbedding.next,
        after,tag,PMF.map,PMF.bind_bind,Function.comp_def] <;> apply PMF.bind_comm
  | inr c => by_cases ok : accept q v <;>
      simp [ok,draw,localPort,externalPort,OAEPChallengeEmbedding.suppliedPort,OAEPChallengeEmbedding.next,
        after,tag,PMF.map,PMF.bind_bind,Function.comp_def]

noncomputable def pairs (D : Trapdoor) (pk : Word) : PMF Pair :=
  (TDF.samp D.t D.impl pk).bind fun x => (TDF.eval D.t D.impl pk x).map (x,·)

theorem embedding {S : Type} (D : Trapdoor) (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Word → Fin 3 × Word → S → PMF (Word × S)) (A : Machine 3)
    (input : Word → Word) (j : ℕ) (s : S) :
    ((TDF.keyGen D.t D.impl).bind fun k =>
      (A.runWith (localPort (pairs D k.1) accept save (other k.1)) (input k.1) (.inl j,s)).bind
        fun z => (draw (pairs D k.1) z.2).map (z.1,·)) =
    (TDF.draw D.t D.impl).bind fun t =>
      (A.runWith (OAEPChallengeEmbedding.suppliedPort ((OAEPImageSampler.machine D).run (OAEPImageSampler.packet t.pk))
        accept save (other t.pk)) (input t.pk) (some j,t.y,s)).map fun z => (z.1,tag t.x z.2) := by
  unfold TDF.draw
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  let μ := pairs D k.1
  have ext := ProbOracleComp.runWith_simulation _ _ (draw μ) (one μ accept save (other k.1))
    (A.machine.runOracle A.time (input k.1)) (Sum.inl j,s)
  apply ext.trans
  have image : μ.map Prod.snd=(OAEPImageSampler.machine D).run (OAEPImageSampler.packet k.1) := by
    rw [OAEPImageSampler.law D k.1 k.2 hk];simp [μ,pairs,PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply Probability.PMF.bind_congr_on_support;intro a _;exact PMF.map_id _
  simp only [draw,PMF.bind_map,μ,pairs,PMF.bind_bind,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support;intro x _
  apply Probability.PMF.bind_congr_on_support;intro y _
  symm
  apply ProbOracleComp.runWith_map_state _ (externalPort μ accept save (other k.1)) (tag x) _ _ (some j,y,s)
  intro q st
  simp only [externalPort,tag,image]
end Foundations.OAEPWitnessSlot
