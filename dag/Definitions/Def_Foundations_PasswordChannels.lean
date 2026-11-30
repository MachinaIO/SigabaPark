import Definitions.Def_Foundations_PasswordID
import Definitions.Def_Foundations_Impl_SchnorrID_Fork

/-! # Password identification in the three-channel direct game
Boneh–Shoup v0.6, Theorem 18.1, p. 720. The prover puts its password in its
first message and sends an empty final response. The verifier saves its Boolean
decision and releases it on a well-formed finish. A direct adversary can stop
without finishing. Its chance of winning is bounded by the chance that its first
enabled verifier-open query contains a preimage. Until this query all answers are
empty. Once an incorrect candidate has been submitted no continuation can win.
-/

namespace Foundations.PasswordChannels
open Cslib SigabaNeo SchnorrID

abbrev W := List Bool
def validGuess (n : ℕ) (digest : W → W) (vk guess : W) : Bool :=
  decide (guess.length = n ∧ digest guess = vk)

/-- The prover sends its password in the initial message. The verifier stores the computed
decision at open and sends no challenge. The final prover message is empty. -/
structure Laws (p : ID.Params) (n : ℕ) (digest : W → W) (I : Impl ID.sig) : Prop where
  gen : ID.gen p I = (uniformWord n).map (fun w => (digest w, w))
  first : ∀ sk, ID.prove1 p I sk = PMF.pure (sk, [])
  challenge : ∀ vk w, ID.verify1 p I vk w = PMF.pure ([], encBit (validGuess n digest vk w))
  response : ∀ sk s c, ID.prove2 p I sk s c = PMF.pure []
  decision : ∀ vk s z, ID.verify2 p I vk s z = PMF.pure s

/-- All oracle replies are empty before the first verifier opens after impersonation begins.
Its query payload is the attempted password. -/
noncomputable def candidate {α : Type} : Split.Prog Q3 W α → Bool → PMF (Option W)
  | .pure _, _ => PMF.pure none
  | .liftBind (.inl n) k, active => (ProbComp.unifOracle n).bind fun i => candidate (k i) active
  | .liftBind (.inr (i,w)) k, active =>
    if i = 1 ∧ active then PMF.pure (some w)
    else candidate (k []) (active || decide (i = 0))

def pre (b : Bool) : ID.GameState := { impersonating := b }
/-- After a rejected candidate the sole session either awaits its finish or is closed. -/
def spent (pending : Bool) : ID.GameState :=
  { impersonating := true, attempts := 1,
    verifiers := [if pending then some (encBit false,true) else none] }

variable {p : ID.Params} {n : ℕ} {digest : W → W} {I : Impl ID.sig}
variable (h : Laws p n digest I)
include h

private theorem reject_step (vk sk : W) (q : Q3) (b : Bool) :
    ∀ x ∈ (odir p I vk sk q (spent b)).support, ∃ b', x.2 = spent b' := by
  obtain ⟨i,w⟩ := q
  rcases fin3_cases i with rfl|rfl|rfl
  · rw [odir_zero]
    intro x hx
    exact ⟨b, ((PMF.mem_support_pure_iff ..).mp hx) ▸ rfl⟩
  · rw [odir_one]
    have hm : ID.mayOpenVerifier ID.Attack.direct (spent b) = false := rfl
    rw [hm]
    intro x hx
    exact ⟨b, ((PMF.mem_support_pure_iff ..).mp hx) ▸ rfl⟩
  · rw [odir_two]
    split <;> try exact fun x hx => ⟨b,((PMF.mem_support_pure_iff ..).mp hx) ▸ rfl⟩
    split <;> try exact fun x hx => ⟨b,((PMF.mem_support_pure_iff ..).mp hx) ▸ rfl⟩
    rename_i j hj
    cases j with
    | zero =>
      cases b <;> simp [spent, List.getD, h.decision, encBit]
    | succ j =>
      have hg : (spent b).verifiers.getD (j+1) none = none := by simp [spent, List.getD]
      rw [hg]
      exact fun x hx => ⟨b,((PMF.mem_support_pure_iff ..).mp hx) ▸ rfl⟩

private theorem reject_run {α : Type} (P : Split.Prog Q3 W α) (vk sk : W) (b : Bool) :
    ((ProbOracleComp.runWith (odir p I vk sk) P (spent b)).map (fun x => x.2.won)) true = 0 := by
  apply (PMF.apply_eq_zero_iff ..).mpr
  intro he
  obtain ⟨x,hx,hw⟩ := (PMF.mem_support_map_iff ..).mp he
  obtain ⟨c,hc⟩ := Split.support_runWith_inv _ (fun s => ∃ b', s = spent b')
    (fun q s ⟨b',hb⟩ => hb ▸ reject_step h vk sk q b') P _ ⟨b,rfl⟩ x hx
  simp [hc,spent] at hw

theorem candidate_dominates {α : Type} (P : Split.Prog Q3 W α) (vk sk : W) (b : Bool) :
    ((ProbOracleComp.runWith (odir p I vk sk) P (pre b)).map (fun x => x.2.won)) true ≤
    ((candidate P b).map (fun w => w.any (validGuess n digest vk))) true := by
  induction P using PFunctor.FreeM.induction generalizing b with
  | pure a => simp [candidate,pre]
  | lift_bind op k ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    cases op with
    | inl k' =>
      rw [Split.runWith_liftBind_inl]
      simp only [candidate, PMF.map_bind, PMF.bind_apply]
      exact tsum_le_tsum fun i => mul_le_mul_right (ih i b) _
    | inr q =>
      obtain ⟨i,w⟩ := q
      rw [Split.runWith_liftBind_inr]
      rcases fin3_cases i with rfl|rfl|rfl
      · rw [odir_zero, PMF.pure_bind]
        simpa [candidate,pre] using ih [] true
      · rw [odir_one]
        cases b with
        | false =>
          change ((PMF.pure ([], pre false)).bind _ |>.map _) true ≤ _
          rw [PMF.pure_bind]
          simpa [candidate] using ih [] false
        | true =>
          rw [show ID.mayOpenVerifier ID.Attack.direct (pre true) = true from rfl]
          simp only [ite_true, h.challenge, PMF.pure_map, PMF.pure_bind,
            candidate, and_self, PMF.pure_apply, Option.any_some]
          cases ha : validGuess n digest vk w with
          | true => simpa only [PMF.pure_map, Option.any_some, ha, ite_true, PMF.pure_apply_self] using (PMF.coe_le_one _ true)
          | false =>
            simpa [ha,spent,pre] using (reject_run h
              (k (encodeTuple [unary 0, []])) vk sk true).le
      · rw [odir_two]
        have hz : ∀ j, (pre b).verifiers.getD j none = none := fun _ => rfl
        split
        · split
          · rw [hz,PMF.pure_bind]; simpa [candidate] using ih [] b
          · rw [PMF.pure_bind]; simpa [candidate] using ih [] b
        · rw [PMF.pure_bind]; simpa [candidate] using ih [] b


/-- Probability of finding a preimage in the first enabled verifier-open message. -/
noncomputable def guessLaw (p : ID.Params) (n : ℕ) (digest : W → W) (A : Machine 3) : PMF Bool :=
  (uniformWord n).bind fun pw =>
    (candidate (A.machine.runOracle A.time (encodeTuple [ID.paramsWord p, digest pw])) false).map
      (fun o => o.any (validGuess n digest (digest pw)))

theorem secure_law (A : Machine 3) :
    prob (ID.exp p I ID.Attack.direct A) (fun r => r.2.won = true) ≤
      (guessLaw p n digest A true).toReal := by
  have he := Split.map_apply_true (ID.exp p I ID.Attack.direct A) (fun r => r.2.won)
  unfold prob
  rw [← he]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  unfold ID.exp guessLaw
  rw [h.gen, PMF.bind_map, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  exact tsum_le_tsum fun pw => mul_le_mul_right
    (candidate_dominates h (A.machine.runOracle A.time (encodeTuple [ID.paramsWord p, digest pw]))
      (digest pw) pw false) _

theorem correct : ID.Correct p I := by
  intro keys hkeys transcript htr
  rw [h.gen, PMF.support_map] at hkeys
  obtain ⟨pw,hpw,rfl⟩ := hkeys
  have hl := Cslib.BitString.length_of_mem_support_uniformList hpw
  simp [ID.honestRun, h.first, h.challenge, h.response, h.decision, validGuess, hl] at htr
  rw [htr]

end Foundations.PasswordChannels
