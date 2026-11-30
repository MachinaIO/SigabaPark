import Definitions.Def_Foundations_PKE_HybridLocalEnc

/-! Boneh–Shoup §11.3.1, p. 438. The comparison samples a fresh public encryption
of the left message. Only that message needs a point-mass encryption law. In the
right experiment correctness alone gives disjoint ciphertext supports. -/
namespace Foundations.PKE.PublicComparison
open SigabaNeo Cslib
abbrev Word := List Bool
variable (p : Params) (I : Impl sig)

theorem decrypt_support (hc : Correct p I) {pk sk m c : Word}
    (hk : (pk,sk) ∈ (keyGen p I).support) (hm : IsMsg p m) (h : c ∈ (enc p I pk m).support)
    {w : Word} (hw : w ∈ (dec p I sk c).support) : w = encResult (some m) := by
  have z := (PMF.mem_support_bind_iff ..).mpr ⟨c,h,hw⟩
  rw [ElGamal.eq_pure_of_apply_eq_one (hc pk sk m hk hm), PMF.mem_support_pure_iff] at z
  exact z

theorem separate (hc : Correct p I) {pk sk m₀ m₁ c : Word}
    (hk : (pk,sk) ∈ (keyGen p I).support) (h₀ : IsMsg p m₀) (h₁ : IsMsg p m₁)
    (hne : m₀ ≠ m₁) (hc₀ : c ∈ (enc p I pk m₀).support) : c ∉ (enc p I pk m₁).support := by
  intro hc₁
  obtain ⟨w,hw⟩ := (dec p I sk c).support_nonempty
  exact hne (List.cons.inj ((decrypt_support p I hc hk h₀ hc₀ hw).symm.trans
    (decrypt_support p I hc hk h₁ hc₁ hw))).2

noncomputable def experiment (m₀ m₁ : Word) (b : Bool) :=
  (keyGen p I).bind fun keys =>
    (ssOracle p I b keys.1 (0,encodeTuple [m₀,m₁]) false).bind fun r =>
      (enc p I keys.1 m₀).map fun c => ([decide (r.1 ≠ c)], r.2)

theorem exact_bit (hc : Correct p I) {m₀ m₁ : Word} (h₀ : IsMsg p m₀) (h₁ : IsMsg p m₁)
    (hlen : m₀.length = m₁.length) (hne : m₀ ≠ m₁)
    (hd : (I.machine Alg.enc).Deterministic) (b : Bool) :
    experiment p I m₀ m₁ b = PMF.pure ([b],true) := by
  unfold experiment
  rw [← PMF.bind_const (keyGen p I) (PMF.pure ([b],true))]
  apply Probability.PMF.bind_congr_on_support
  intro keys hk
  obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det _ hd (encodeTuple [paramsWord p,keys.1,m₀])
  have hp : ∃ c, enc p I keys.1 m₀ = PMF.pure c := by
    unfold enc
    rw [Glue.out1_eq_map _ _ rfl,hw,PMF.pure_map]
    exact ⟨_,rfl⟩
  obtain ⟨c,hc'⟩ := hp
  have hcm : c ∈ (enc p I keys.1 m₀).support := by simp [hc']
  have ha : decodeArgs 2 (encodeTuple [m₀,m₁]) = some [m₀,m₁] :=
    CPACipher.decodeArgs_encodeTuple [m₀,m₁]
  cases b
  · simp [ssOracle,encAnswer,ha,h₀,h₁,hlen,hc',PMF.pure_bind,PMF.pure_map]
  · simp only [ssOracle, Bool.false_eq_true, ↓reduceIte,encAnswer,ha,h₀,h₁,hlen,and_self,
      ite_true,hc',PMF.bind_map,Function.comp_apply,PMF.pure_map]
    rw [← PMF.bind_const (enc p I keys.1 m₁) (PMF.pure ([true],true))]
    apply Probability.PMF.bind_congr_on_support
    intro d hmem
    have hdc : d ≠ c := fun e => separate p I hc hk h₀ h₁ hne hcm (e ▸ hmem)
    simp [hdc]

end Foundations.PKE.PublicComparison
