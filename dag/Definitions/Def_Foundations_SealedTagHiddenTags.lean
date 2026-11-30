import Definitions.Def_Foundations_SealedTagOneSignature

/-! Replacing every unselected signature by zeroes leaves the transcript
law unchanged, while preserving the selected signing pair and its whole pad. -/
namespace Foundations.SealedTagHiddenTags
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature

theorem row (v n t : ℕ) (m tag : W) (hl : tag.length=t) (hn : m.length+t≤n) (s : History) :
    (uniformOfFintype (BitString v × BitString n)).map (fun z =>
      let r := record false m tag (PRF.funWord z.1) (PRF.funWord z.2)
      (wire r,r::s)) =
    (uniformOfFintype (BitString v)).bind (fun iv => (uniformWord (m.length+t)).map fun payload =>
      let r := (⟨PRF.funWord iv,payload,none⟩ : Row)
      (wire r,r::s)) := by
  rw [← uniformOfFintype_prod (BitString v) (BitString n),PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext iv
  rw [PMF.map_comp]
  have he := StreamCipher.uniformWord_bind_xorWord n (m++tag) (by simp [hl,hn])
  rw [show (fun k => PMF.pure (OTP.xorWord (m++tag) k)) = PMF.pure ∘ (OTP.xorWord (m++tag)) from rfl,
    PMF.bind_pure_comp,List.length_append,hl] at he
  rw [← he,PMF.map_comp]
  change _ = (((uniformOfFintype (BitString n)).map PRF.funWord).map _)
  rw [PMF.map_comp]
  rfl

theorem same (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t) :
    localOracle p I k v n t j false = localOracle p I k v n t j true := by
  funext q s
  by_cases hm : MAC.IsMsg p q.2
  · by_cases hj : s.length=j
    · simp [localOracle,hm,hj]
    · simp only [localOracle,hm,ite_true,hj,decide_false,Bool.not_false,Bool.true_and,
        Bool.false_and,Bool.false_eq_true,ite_false,PMF.pure_map]
      simp only [← PMF.bind_pure_comp,Function.comp_def]
      rw [PMF.bind_comm]
      let common := (uniformOfFintype (BitString v)).bind (fun iv => (uniformWord (q.2.length+t)).map fun u =>
        let r := (⟨PRF.funWord iv,u,none⟩ : Row)
        (wire r,r::s))
      have e (tag : W) (ht : tag.length=t) :
          (uniformOfFintype (BitString v × BitString n)).bind (fun z =>
            let r := record false q.2 tag (PRF.funWord z.1) (PRF.funWord z.2)
            PMF.pure (wire r,r::s)) = common := by
        rw [← show _ = common from row v n t q.2 tag ht (fits _ hm) s]
        rfl
      rw [e _ (List.length_replicate ..),← PMF.bind_const (MAC.sign p I k q.2) common]
      exact bind_congr_on_support _ _ _ (fun tag ht => e tag (width _ hm _ ht))
  · simp [localOracle,hm]

theorem real_trial (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    (forger p v n t j A w).IsQueryBounded 1 ∧
    (A.runWith (localOracle p I k v n t j false) w []).bind
      (fun z => MAC.forgeryWins p I k (signed z.2) (candidate n t z.1 z.2)) =
      (ProbOracleComp.runWith (MAC.signOracle p I k) (forger p v n t j A w) []).bind
        (fun z => MAC.forgeryWins p I k z.2 z.1) := by
  rw [same p I k v n t j fits width]
  obtain ⟨hq,he⟩ := experiment p I k v n t j A w
  exact ⟨hq,he.symm⟩

end Foundations.SealedTagHiddenTags
