import Definitions.Def_Foundations_SaltedTargetRelay
import Definitions.Def_Foundations_MerkleSlotExtraction

/-! # Adaptive target-collision reduction for randomized hash-then-sign

The target adversary chooses one legal query ordinal privately, commits through
the native TCR oracle and submits the message of the final forgery. A forgery
on a repeated signed payload costs at most Q times its collision probability. -/
namespace Foundations.SaltedTargetGame
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay
open MerkleSlotExtraction (test)
abbrev Output := W × W × W
abbrev View := Output × Log

def collision (H : W → W → W) (p : TCRHash.Params) (m : W) : Option (W × W) → Prop
  | none => False
  | some (old,r) => TCRHash.IsMsg p m ∧ m≠old ∧ H r m=H r old

noncomputable def forger (p : TCRHash.Params) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] : ProbOracleComp Ch W := do
  let j ← ProbOracleComp.sample (ProbComp.uniform (Fin Q))
  let z ← relay p j.val sign A 0
  pure z.1

noncomputable def game (p : TCRHash.Params) (h : Impl TCRHash.sig) (B : ProbOracleComp Ch W) :=
  (ProbOracleComp.runWith (TCRHash.tcrOracle p) B none).bind fun out =>
    match out.2 with
    | none => PMF.pure false
    | some (old,r) =>
      if TCRHash.IsMsg p out.1 ∧ out.1≠old then (TCRHash.hash p h r old).bind fun a =>
        (TCRHash.hash p h r out.1).map fun b => decide (a=b)
      else PMF.pure false

theorem native (p : TCRHash.Params) (h : Impl TCRHash.sig) (A : Machine 1) :
    game p h (A.machine.runOracle A.time (TCRHash.paramsWord p))=TCRHash.tcrExp p h A := rfl

theorem law (p : TCRHash.Params) (h : Impl TCRHash.sig) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] :
    game p h (forger p sign A Q) = (uniformOfFintype (Fin Q)).bind fun j =>
      (ProbOracleComp.runWith (honest p sign) A []).map
        (test (fun z => collision (NativeSaltedSignature.digest p h) p z.1.1 z.2[j.val]?)) := by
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
    by_cases valid : TCRHash.IsMsg p m ∧ m≠old
    · have hh (w : W) := Classical.choose_spec (NativeSaltedSignature.pointMass p h salt w)
      change ∀ w : W,TCRHash.hash p h salt w=PMF.pure (NativeSaltedSignature.digest p h salt w) at hh
      simp [eq,valid,hh,test,collision,Function.comp_def,valid.1,valid.2,eq_comm]
    · by_cases ok : TCRHash.IsMsg p m
      · have same : m=old := by by_contra hn;exact valid ⟨ok,hn⟩
        simp [eq,valid,test,collision,same]
      · simp [eq,valid,test,collision,ok]

def repeated (p : TCRHash.Params) (H : W → W → W) (Q : ℕ) (z : View) :=
  z.2.length≤Q ∧ TCRHash.IsMsg p z.1.1 ∧ (∀ a∈z.2,a.1≠z.1.1) ∧
    ∃ a∈z.2, RandomizedDigestSign.input H a.2 a.1=RandomizedDigestSign.input H z.1.2.1 z.1.1

theorem witness (p : TCRHash.Params) (H : W → W → W) (Q : ℕ) (z : View) (hz : repeated p H Q z) :
    ∃ j : Fin Q, collision H p z.1.1 z.2[j.val]? := by
  obtain ⟨bound,valid,fresh,a,ha,eq⟩ := hz
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ha
  have slot : z.2[i]?=some a := by simp [List.getElem?_eq_getElem hi,he]
  have heq := SigabaNeo.encodeTuple_injective eq
  change [a.2,H a.2 a.1]=[z.1.2.1,H z.1.2.1 z.1.1] at heq
  simp only [List.cons.injEq,and_true] at heq
  exact ⟨⟨i,by omega⟩,by rw [slot];exact ⟨valid,Ne.symm (fresh a ha),by rw [heq.1] at *;exact heq.2.symm⟩⟩

theorem loss (p : TCRHash.Params) (h : Impl TCRHash.sig) (sign : W → W → ProbComp W)
    (A : ProbOracleComp Ch Output) (Q : ℕ) [NeZero Q] :
    ((ProbOracleComp.runWith (honest p sign) A []).map (test (repeated p (NativeSaltedSignature.digest p h) Q))) true ≤
      (Q : ENNReal)*(game p h (forger p sign A Q)) true := by
  classical
  let V := ProbOracleComp.runWith (honest p sign) A []
  let H := NativeSaltedSignature.digest p h
  let guesses := uniformOfFintype (Fin Q)
  let hits := fun (z : View) (j : Fin Q) => test (fun j : Fin Q => collision H p z.1.1 z.2[j.val]?) j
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

end Foundations.SaltedTargetGame
