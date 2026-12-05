import Definitions.Def_Foundations_Impl_NaorCommitment
import Definitions.Def_Foundations_Impl_CRCombiner

/-! # The real and uniform-pad games for Naor bit commitment
The public mask is sampled independently and revealed before the adaptive choice
of messages. Only the first valid query consumes the challenge. -/

namespace Foundations.NaorCommitment
open SigabaNeo Cslib OTP

noncomputable def selected (b : Bool) (q : Fin 1 × List Bool) : Option Bool :=
  match decodeArgs 2 q.2 with
  | some [[i],[j]] => some (if b then j else i)
  | _ => none

def mask (r : List Bool) (i : Bool) (z : List Bool) :=
  if i then xorWord z r else z

noncomputable def padOracle (μ : PMF (List Bool)) (b : Bool) (r : List Bool)
    (q : Fin 1 × List Bool) (done : Bool) : PMF (List Bool × Bool) :=
  if done then PMF.pure ([],true) else
    match selected b q with
    | none => PMF.pure ([],false)
    | some i => μ.map fun z => (mask r i z,true)

noncomputable def padGame (sec n : ℕ) (μ : PMF (List Bool)) (b : Bool) (A : Machine 1) :=
  (uniformWord n).bind fun r =>
    A.runWith (padOracle μ b r) (Commitment.advInput (params sec) r) false

private theorem isMsg_iff (sec : ℕ) (m : List Bool) :
    Commitment.IsMsg (params sec) m ↔ m.length = 1 := by
  simp [Commitment.IsMsg,params,HasLen]

theorem real_oracle {sec k n G I} (h : Laws sec k n G I) (b : Bool) (r : List Bool)
    (hr : r.length = n) :
    Commitment.hidOracle (params sec) I b r = padOracle ((uniformWord k).map G) b r := by
  funext q done
  cases done
  · rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨u, _ | ⟨v, _ | ⟨w,rest⟩⟩⟩⟩ <;>
      simp [Commitment.hidOracle,padOracle,selected,hq,isMsg_iff]
    cases u with
    | nil => simp
    | cons i us =>
      cases us with
      | cons a t => simp
      | nil =>
        cases v with
        | nil => simp
        | cons j vs =>
          cases vs with
          | cons a t => simp
          | nil =>
            cases b <;> simp [h.commit r _ hr,PMF.map_comp,value,mask,Function.comp_def]
  · simp [Commitment.hidOracle,padOracle]

theorem real_game {sec k n G I} (h : Laws sec k n G I) (b : Bool) (A : Machine 1) :
    Commitment.hidExp (params sec) I b A = padGame sec n ((uniformWord k).map G) b A := by
  unfold Commitment.hidExp padGame
  rw [h.setup]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [real_oracle h b r (BitString.length_of_mem_support_uniformList hr)]

theorem uniform_mask (n : ℕ) (r : List Bool) (i : Bool) :
    (uniformWord n).map (mask r i) = uniformWord n := by
  cases i
  · exact PMF.map_id _
  · exact BitString.uniformList_map_of_bijective _ (xorWord_right_bijective r)
      (fun _ => length_xorWord _ _) n

theorem ideal_oracle (n : ℕ) (r : List Bool) :
    padOracle (uniformWord n) false r = padOracle (uniformWord n) true r := by
  funext q done
  cases done
  · rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨u, _ | ⟨v, _ | ⟨w,rest⟩⟩⟩⟩ <;>
      simp [padOracle,selected,hq]
    cases u with
    | nil => rfl
    | cons i us =>
      cases us with
      | cons _ _ => rfl
      | nil =>
        cases v with
        | nil => rfl
        | cons j vs =>
          cases vs with
          | cons _ _ => rfl
          | nil =>
            have eqv (a : Bool) :
                (uniformWord n).map (fun z => (mask r a z,true)) =
                (uniformWord n).map (fun z => (z,true)) := by
              change (uniformWord n).map ((fun z => (z,true)) ∘ mask r a) = _
              rw [← PMF.map_comp,uniform_mask]
            exact (eqv i).trans (eqv j).symm
  · rfl

theorem ideal_game (sec n : ℕ) (A : Machine 1) :
    padGame sec n (uniformWord n) false A = padGame sec n (uniformWord n) true A := by
  unfold padGame
  simp_rw [ideal_oracle n]

/-- Draw the challenge word before the interaction with the adversary. -/
theorem presample_at (r w : List Bool) (μ : PMF (List Bool)) (b : Bool) (A : Machine 1) :
    A.runWith (padOracle μ b r) w false =
      μ.bind (fun z => A.runWith (padOracle (PMF.pure z) b r) w false) := by
  unfold Machine.runWith
  have hf := OneShot.bind_runWith_factor (PMF.pure ()) (fun _ => μ)
    (fun _ => padOracle μ b r) (fun z => padOracle (PMF.pure z) b r)
    (by intros; rfl) (by intros; rfl) (fun q => ?fresh) (fun _ _ q => ?fac)
    (A.machine.runOracle A.time w)
  · simpa using hf
  case fresh =>
    cases eqv : selected b q with
    | none => exact Or.inl fun z => by simp [padOracle,eqv]
    | some i =>
      exact Or.inr ⟨fun z => PMF.pure (mask r i z),fun z => by simp [padOracle,eqv]⟩
  case fac =>
    cases eqv : selected b q with
    | none => simp [padOracle,eqv]
    | some i => simp [padOracle,eqv,← PMF.bind_pure_comp,Function.comp_def]

theorem gen_real {p : PRG.Params} {g : Impl PRG.sig} {G : List Bool → List Bool}
    (hg : ∀ s, s.length = p.seedLen → PRG.gen p g s = PMF.pure (G s)) :
    PRG.realInstance p g = ((uniformWord p.seedLen).map G).map (PRG.challengeWord p) := by
  unfold PRG.realInstance
  rw [PMF.map_comp, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  rw [hg s (BitString.length_of_mem_support_uniformList hs),PMF.pure_map]
  rfl

end Foundations.NaorCommitment
