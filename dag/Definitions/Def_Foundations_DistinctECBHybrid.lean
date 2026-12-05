import Definitions.Def_Foundations_DistinctECBGame

namespace Foundations.DistinctECB.Game
open SigabaNeo Cslib PRFOutputBlocks

/-- Real ECB with a single secret key across the one-shot attack. -/
noncomputable def realExp (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (L : ℕ) (b : Bool) (A : Machine 1) :=
  (uniformWord p.keyLen).bind fun k => A.runWith (oracle (n := p.blockLen) L (fun z d =>
    Cipher.enc (Runtime.params s p z.count) (Runtime.impl s p z.count E) k
      (points (select z d)).flatten) b) (Cipher.paramsWord (publicParams s p L)) false

/-- The block-function hybrid evaluates the blocks of the adversary's chosen
plaintext in their submitted order, under one fixed oracle. -/
noncomputable def hybrid (s : ℕ) (p : BlockCipher.Params) (L : ℕ)
    (law : PMF (List Bool → PMF (List Bool))) (b : Bool) (A : Machine 1) :=
  law.bind fun f => A.runWith (oracle (n := p.blockLen) L (fun z d =>
    collect (PRPSwitch.prfParams 0 p.keyLen p.blockLen) f (points (select z d))) b)
    (Cipher.paramsWord (publicParams s p L)) false

theorem real_eq (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (L : ℕ) (b : Bool)
    (A : Machine 1) : realExp s p E L b A = hybrid s p L (BlockCipher.realPerm p E) b A := by
  rw [hybrid,BlockCipher.realPerm,PMF.bind_map,realExp]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  congr 1
  apply congrArg (fun r => oracle (n := p.blockLen) L r b)
  funext z d
  let xs := points (select z d)
  have hw : ∀ x ∈ xs, x.length = p.blockLen := by
    intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact PRF.funWord_length _
  have he := Runtime.enc s p E k (BitString.length_of_mem_support_uniformList hk) xs hw
  rw [show xs.length = z.count by simp [xs,points]] at he
  exact he.trans (Runtime.collect_pure p E k xs hw).symm

theorem ideal_eq (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (b : Bool) (A : Machine 1) :
    hybrid s p L (BlockCipher.idealPerm p) b A = idealExp s p L b A := by
  rw [hybrid,BlockCipher.idealPerm,PMF.bind_map,idealExp]
  congr 1
  funext π
  simp only [Function.comp_apply]
  congr 1
  apply congrArg (fun r => oracle (n := p.blockLen) L r b)
  funext z d
  change collect _ (PRF.applyFun (⇑π)) _ = _
  rw [DeterministicCounter.Switch.word_law 0 p.keyLen p.blockLen z.count (select z d)]
  simp [bytes,List.map_ofFn,Function.comp_def]

theorem advantage (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (L : ℕ) (A : Machine 1) :
    ∃ b : Bool, |outputsOne (realExp s p E L false A) - outputsOne (realExp s p E L true A)| ≤
      2*|outputsOne (hybrid s p L (BlockCipher.realPerm p E) b A) -
        outputsOne (hybrid s p L (BlockCipher.idealPerm p) b A)| := by
  let r := fun b => outputsOne (realExp s p E L b A)
  let i := outputsOne (idealExp s p L false A)
  have ht := abs_sub_le (r false) i (r true)
  by_cases h : |r false-i| ≤ |r true-i|
  · refine ⟨true,?_⟩
    rw [← real_eq,ideal_eq,← equal_ideal]
    change |r false-r true| ≤ 2*|r true-i|
    rw [abs_sub_comm i] at ht
    linarith
  · refine ⟨false,?_⟩
    rw [← real_eq,ideal_eq]
    change |r false-r true| ≤ 2*|r false-i|
    rw [abs_sub_comm i] at ht
    linarith

end Foundations.DistinctECB.Game
