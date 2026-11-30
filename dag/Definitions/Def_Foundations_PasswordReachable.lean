import Definitions.Def_Foundations_PasswordChannels
import Definitions.Def_Foundations_ElGamal_Machines

/-! # Password protocol laws on reachable inputs
The key generator draws an n-bit password. Only public keys in its image and the
verifier states encoding its decision occur in the direct game. An attempted
password or final adversarial response can still have arbitrary length.
-/
namespace Foundations.PasswordReachable
open Cslib SigabaNeo SchnorrID PasswordChannels

def GoodKey (n : ℕ) (digest : W → W) (vk : W) : Prop :=
  ∃ pw, pw.length = n ∧ digest pw = vk

structure Protocol (p : ID.Params) (n : ℕ) (digest : W → W) (I : Impl ID.sig) : Prop where
  gen : ID.gen p I = (uniformWord n).map (fun w => (digest w,w))
  first : ∀ sk, sk.length = n → ID.prove1 p I sk = PMF.pure (sk,[])
  challenge : ∀ vk, GoodKey n digest vk → ∀ w,
    ID.verify1 p I vk w = PMF.pure ([],encBit (validGuess n digest vk w))
  response : ∀ sk, sk.length = n → ID.prove2 p I sk [] [] = PMF.pure []
  decision : ∀ vk, GoodKey n digest vk → ∀ b z,
    ID.verify2 p I vk (encBit b) z = PMF.pure (encBit b)

theorem impossible_old_laws (p : ID.Params) (n : ℕ) (digest : W → W) (I : Impl ID.sig) :
    ¬ PasswordChannels.Laws p n digest I := by
  intro old
  let M := I.machine ID.Alg.verify2
  let s := List.replicate (M.time+1) true
  have hm : s ∈ (ID.verify2 p I [] s []).support := by simp [old.decision]
  rw [ID.verify2,Glue.out1_eq_map _ _ rfl, PMF.support_map] at hm
  obtain ⟨w,hw,eq⟩ := hm
  have hl := (ElGamalM.length_dec1_le w).trans (ElGamalM.length_le_time_of_mem _ _ _ hw)
  change (StreamCipher.dec1 w) = s at eq
  rw [eq] at hl
  change (List.replicate (M.time+1) true).length ≤ M.time at hl
  simp at hl

variable {p : ID.Params} {n : ℕ} {digest : W → W} {I : Impl ID.sig}
variable (h : Protocol p n digest I)
include h

private theorem reject_step (vk sk : W) (good : GoodKey n digest vk) (q : Q3) (b : Bool) :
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
      have hd (z : W) : ID.verify2 p I vk [false] z = PMF.pure [false] := h.decision vk good false z
      cases b <;> simp [spent, List.getD, hd, encBit]
    | succ j =>
      have hg : (spent b).verifiers.getD (j+1) none = none := by simp [spent, List.getD]
      rw [hg]
      exact fun x hx => ⟨b,((PMF.mem_support_pure_iff ..).mp hx) ▸ rfl⟩

private theorem reject_run {α : Type} (P : Split.Prog Q3 W α) (vk sk : W) (good : GoodKey n digest vk) (b : Bool) :
    ((ProbOracleComp.runWith (odir p I vk sk) P (spent b)).map (fun x => x.2.won)) true = 0 := by
  apply (PMF.apply_eq_zero_iff ..).mpr
  intro he
  obtain ⟨x,hx,hw⟩ := (PMF.mem_support_map_iff ..).mp he
  obtain ⟨c,hc⟩ := Split.support_runWith_inv _ (fun s => ∃ b', s = spent b')
    (fun q s ⟨b',hb⟩ => hb ▸ reject_step h vk sk good q b') P _ ⟨b,rfl⟩ x hx
  simp [hc,spent] at hw

theorem candidate_dominates {α : Type} (P : Split.Prog Q3 W α) (vk sk : W) (good : GoodKey n digest vk) (b : Bool) :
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
          simp only [ite_true, h.challenge vk good, PMF.pure_map, PMF.pure_bind,
            candidate, and_self, PMF.pure_apply, Option.any_some]
          cases ha : validGuess n digest vk w with
          | true => simpa only [PMF.pure_map, Option.any_some, ha, ite_true, PMF.pure_apply_self] using (PMF.coe_le_one _ true)
          | false =>
            simpa [ha,spent,pre] using (reject_run h
              (k (encodeTuple [unary 0, []])) vk sk good true).le
      · rw [odir_two]
        have hz : ∀ j, (pre b).verifiers.getD j none = none := fun _ => rfl
        split
        · split
          · rw [hz,PMF.pure_bind]; simpa [candidate] using ih [] b
          · rw [PMF.pure_bind]; simpa [candidate] using ih [] b
        · rw [PMF.pure_bind]; simpa [candidate] using ih [] b


theorem secure_law (A : Machine 3) :
    prob (ID.exp p I ID.Attack.direct A) (fun r => r.2.won = true) ≤
      (guessLaw p n digest A true).toReal := by
  have he := Split.map_apply_true (ID.exp p I ID.Attack.direct A) (fun r => r.2.won)
  unfold prob
  rw [← he]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  unfold ID.exp guessLaw
  rw [h.gen, PMF.bind_map, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  apply tsum_le_tsum
  intro pw
  by_cases hp : pw ∈ (uniformWord n).support
  · exact mul_le_mul_right
      (candidate_dominates h (A.machine.runOracle A.time (encodeTuple [ID.paramsWord p, digest pw]))
        (digest pw) pw ⟨pw,Cslib.BitString.length_of_mem_support_uniformList hp,rfl⟩ false) _
  · simp [(PMF.apply_eq_zero_iff ..).mpr hp]

theorem correct : ID.Correct p I := by
  intro keys hkeys transcript htr
  rw [h.gen, PMF.support_map] at hkeys
  obtain ⟨pw,hpw,rfl⟩ := hkeys
  have hl := Cslib.BitString.length_of_mem_support_uniformList hpw
  have good : GoodKey n digest (digest pw) := ⟨pw,hl,rfl⟩
  simp [ID.honestRun, h.first pw hl, h.challenge _ good, h.response pw hl, h.decision _ good, validGuess, hl] at htr
  rw [htr]

end Foundations.PasswordReachable
