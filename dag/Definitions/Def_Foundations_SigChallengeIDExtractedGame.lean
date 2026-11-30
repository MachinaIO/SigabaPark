import Definitions.Def_Foundations_SigChallengeIDFreshWitness
import Definitions.Def_Foundations_SigChallengeIDCaptureTape

/-! # Whole-run probability of extracting a fresh accepting pair

From each successful run outside the replay event one recovers a well-sized
challenge and verifier-accepted response, including when the adversary returns
an unrelated output or continues its interaction after first winning.
-/
namespace Foundations.SigChallengeIDExtractedGame
open SigabaNeo Cslib MACChallengeIDTrace SigChallengeIDExtraction SigChallengeIDFreshWitness

def Valid (p : ID.Params) (I : Impl ID.sig) (n : ℕ) (vk : W) (s : State) : Prop :=
  ∃ c z, s.2=some (c,z) ∧ c.length=n ∧ c∉s.1.past ∧ encBit true ∈ (ID.verify2 p I vk c z).support

noncomputable def success (p : ID.Params) (I : Impl ID.sig) (n : ℕ) (atk : ID.Attack)
    (A : Machine atk.channels.length) : ENNReal :=
  ∑' k, (ID.gen p I) k * (A.runWith (SigChallengeIDExtraction.oracle p I atk k.1 k.2)
    (encodeTuple [ID.paramsWord p,if atk.givesVk then k.1 else []]) (({} : Trace),none)).toOuterMeasure
      {x | Valid p I n k.1 x.2}

theorem extraction (p : ID.Params) (I : Impl ID.sig) (n : ℕ)
    (unif : ∀ v t, ID.verify1 p I v t=(uniformWord n).map (fun c => (c,c)))
    (atk : ID.Attack) (A : Machine atk.channels.length) :
    (ID.exp p I atk A).toOuterMeasure {x | x.2.won=true} ≤
      success p I n atk A + (A.time.choose 2 : ℕ) * ((1 : ENNReal)/2^n) := by
  refine (win_split p I n unif atk A).trans (add_le_add ?_ le_rfl)
  rw [projection,SigChallengeIDExtraction.experiment,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro k
  apply mul_le_mul' le_rfl
  apply PMF.toOuterMeasure_mono
  rintro x ⟨ev,hx⟩
  obtain ⟨c,z,eq,acc⟩ := supported p I atk k.1 k.2 _ A x hx ev.1
  have safe := (fresh_run p I atk k.1 k.2 _ n unif A x hx).2 c z eq
  exact ⟨c,z,eq,safe.2.2,safe.2.1 ev.2,acc⟩

end Foundations.SigChallengeIDExtractedGame
