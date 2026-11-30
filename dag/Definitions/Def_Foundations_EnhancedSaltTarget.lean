import Definitions.Def_Foundations_SaltedTargetGame

/-! # Enhanced target collision game with adaptive signing

Boneh–Shoup Exercise 8.27 and §14.1.1. The client commits a legal message before receiving the key and submits both a replacement key and a message. The challenger checks the replacement key length, message domain, pair inequality and the two native hash evaluations. -/
namespace Foundations.EnhancedSaltTarget
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay
open SaltedTargetGame (View Output)
open MerkleSlotExtraction (test)
def collision (H : W → W → W) (p : TCRHash.Params) (m r₁ : W) : Option (W × W) → Prop
  | none => False
  | some (old,r) => r₁.length=p.keyLen ∧ TCRHash.IsMsg p m ∧ (r₁,m)≠(r,old) ∧ H r₁ m=H r old

noncomputable def forger (p : TCRHash.Params) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] : ProbOracleComp Ch (W × W) := do
  let j ← ProbOracleComp.sample (ProbComp.uniform (Fin Q))
  let z ← relay p j.val sign A 0
  pure (z.2.1,z.1)

noncomputable def game (p : TCRHash.Params) (h : Impl TCRHash.sig) (B : ProbOracleComp Ch (W × W)) :=
  (ProbOracleComp.runWith (TCRHash.tcrOracle p) B none).bind fun out =>
    match out.2 with
    | none => PMF.pure false
    | some (old,r) =>
      if out.1.1.length=p.keyLen ∧ TCRHash.IsMsg p out.1.2 ∧ out.1≠(r,old) then (TCRHash.hash p h r old).bind fun a =>
        (TCRHash.hash p h out.1.1 out.1.2).map fun b => decide (a=b)
      else PMF.pure false

theorem law (p : TCRHash.Params) (h : Impl TCRHash.sig) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] :
    game p h (forger p sign A Q) = (uniformOfFintype (Fin Q)).bind fun j =>
      (ProbOracleComp.runWith (honest p sign) A []).map
        (test (fun z => collision (NativeSaltedSignature.digest p h) p z.1.1 z.1.2.1 z.2[j.val]?)) := by
  classical
  unfold game forger
  simp only [ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.bind_bind]
  apply bind_congr_on_support;intro j _
  have law := simulation p j.val sign A []
  simp only [List.length_nil,List.getElem?_nil] at law
  rw [ProbOracleComp.runWith_bind,law,PMF.bind_map]
  simp only [Function.comp_def,ProbOracleComp.runWith_pure,PMF.bind_bind,PMF.pure_bind]
  rw [← PMF.bind_pure_comp]
  apply bind_congr_on_support
  rintro ⟨⟨m,r,s⟩,l⟩ _
  cases eq : l[j.val]? with
  | none => simp [eq,test,collision,Function.comp_def]
  | some a =>
    obtain ⟨old,salt⟩ := a
    have hh (k w : W) : TCRHash.hash p h k w=PMF.pure (NativeSaltedSignature.digest p h k w) :=
      Classical.choose_spec (NativeSaltedSignature.pointMass p h k w)
    by_cases hk : r.length=p.keyLen <;> by_cases hm : TCRHash.IsMsg p m <;>
      by_cases hr : r=salt <;> by_cases he : m=old <;>
      simp [eq,hk,hm,hr,he,hh,test,collision,Function.comp_def,eq_comm] <;> aesop

def repeated (p : TCRHash.Params) (H : W → W → W) (Q : ℕ) (z : View) :=
  z.2.length≤Q ∧ z.1.2.1.length=p.keyLen ∧ TCRHash.IsMsg p z.1.1 ∧ (∀ a∈z.2,a.1≠z.1.1) ∧
    ∃ a∈z.2, H a.2 a.1=H z.1.2.1 z.1.1

theorem witness (p : TCRHash.Params) (H : W → W → W) (Q : ℕ) (z : View) (hz : repeated p H Q z) :
    ∃ j : Fin Q, collision H p z.1.1 z.1.2.1 z.2[j.val]? := by
  obtain ⟨bound,key,valid,fresh,a,ha,eq⟩ := hz
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ha
  have slot : z.2[i]?=some a := by simp [List.getElem?_eq_getElem hi,he]
  refine ⟨⟨i,by omega⟩,?_⟩
  rw [slot]
  exact ⟨key,valid,fun he => fresh a ha (congrArg Prod.snd he).symm,eq.symm⟩

theorem loss (p : TCRHash.Params) (h : Impl TCRHash.sig) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] :
    ((ProbOracleComp.runWith (honest p sign) A []).map (test (repeated p (NativeSaltedSignature.digest p h) Q))) true ≤
      (Q : ENNReal)*(game p h (forger p sign A Q)) true := by
  classical
  let V := ProbOracleComp.runWith (honest p sign) A []
  let H := NativeSaltedSignature.digest p h
  let guesses := uniformOfFintype (Fin Q)
  let hits := fun (z : View) (j : Fin Q) => test (fun j : Fin Q => collision H p z.1.1 z.1.2.1 z.2[j.val]?) j
  have one (z : View) : PMF.pure (test (repeated p H Q) z) true ≤ (Q:ENNReal)*(guesses.map (hits z)) true := by
    by_cases hh : repeated p H Q z
    · obtain ⟨j,hj⟩ := witness p H Q z hh
      have hb : guesses j ≤ (guesses.map (hits z)) true := by
        rw [PMF.map_apply]
        apply le_trans _ (ENNReal.le_tsum j)
        simp [hits,test,hj]
      have inv := ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne Q : (Q:ENNReal)≠0) (ENNReal.natCast_ne_top Q)
      simpa [test,hh,guesses,uniformOfFintype_apply,inv] using mul_le_mul_of_nonneg_left hb (zero_le (a:=(Q:ENNReal)))
    · simp [test,hh]
  rw [law]
  change _≤(Q:ENNReal)*((guesses.bind fun j => V.map (fun z => hits z j)) true)
  have comm : (guesses.bind fun j => V.map (fun z => hits z j)) = V.bind fun z => guesses.map (hits z) := by
    simp only [← PMF.bind_pure_comp,Function.comp_def];apply PMF.bind_comm
  rw [comm,PMF.bind_apply,← ENNReal.tsum_mul_left,← PMF.bind_pure_comp,PMF.bind_apply]
  apply tsum_le_tsum;intro z
  simpa [Function.comp_def,mul_left_comm] using mul_le_mul_of_nonneg_left (one z) (zero_le (a:=V z))

end Foundations.EnhancedSaltTarget
