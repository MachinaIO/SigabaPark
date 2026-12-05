import Definitions.Def_Foundations_HashExtensionPair

/-! # Uniform bound for collisions under any key-independent choice of messages
The pair and its common terminal block are hardwired into a clocked two-query
machine. Its cost bound depends only on the block and output length limits. -/
namespace Foundations.HashExtensionPair
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock

theorem pure_eval (p : Params) (I : Impl PRF.sig) (k : W) (s : Msg) :
    ∃ y, eval p I k s = PMF.pure y := by
  obtain ⟨y,hy⟩ := CarterWegmanPoly.run_pure (I.machine PRF.Alg.eval)
    (I.deterministic PRF.Alg.eval rfl) (encodeTuple [paramsWord p,k,encodeTuple s])
  refine ⟨(decodeTuple (PRF.sig PRF.Alg.eval).outputs.length y).getD 0 [],?_⟩
  unfold eval PRF.evalWith out1 Impl.run
  rw [hy]; simp

noncomputable def value (p : Params) (I : Impl PRF.sig) (k : W) (s : Msg) :=
  (pure_eval p I k s).choose

def extendable (p : Params) (I : Impl PRF.sig) : Prop :=
  ∀ k : W, k.length = p.keyLen → ∀ s t, admissible p s → admissible p t →
    ∀ a : W, a.length=p.blockLen → value p I k s = value p I k t →
      value p I k (s++[a]) = value p I k (t++[a])

theorem pair_eq (p : Params) (I : Impl PRF.sig) (s t : Msg) : pairLaw p I s t =
    (uniformWord p.keyLen).map fun k => decide (value p I k s = value p I k t) := by
  rw [pairLaw,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext k
  rw [(pure_eval p I k s).choose_spec,(pure_eval p I k t).choose_spec,PMF.pure_bind,PMF.pure_map]
  rfl

def queryLength (p : Params) := (2*p.blockLen+1)*p.maxBlocks
noncomputable def errorBound (p : Params) := Real.sqrt ((HashExtensionProbe.budget (queryLength p) p.outLen : ℝ) /
  2^p.secBits) + 1/(2:ℝ)^p.outLen

theorem pair_bound (p : Params) (I : Impl PRF.sig) (hn : 0<p.blockLen)
    (wf : WellFormed p I) (hs : PrefixFreeSecure p I) (he : extendable p I)
    (s t : Msg) (vs : admissible p s) (vt : admissible p t) (hne : s ≠ t) :
    prob (pairLaw p I s t) (·=true) ≤ errorBound p := by
  obtain ⟨_,_,va,vb,_,_,_⟩ := extended p hn s t vs vt hne
  have size (u : Msg) (hu : IsInput p u) : (encodeTuple u).length ≤ queryLength p := by
    rw [Glue.length_encodeTuple_eq u p.blockLen hu.2]
    unfold queryLength
    nlinarith [Nat.mul_le_mul_left (2*p.blockLen+1) hu.1]
  have cost := HashExtensionProbe.estimate _ _ p.outLen _ (size _ va) (size _ vb)
  have budget : ((probe p s t).cost : ℝ) ≤ HashExtensionProbe.budget (queryLength p) p.outLen := by
    exact_mod_cast cost
  let d := prob (pairLaw p I (ext p s t) (extR p s t)) (·=true)
  let i := 1/(2:ℝ)^p.outLen
  have sec := hs (probe p s t)
  rw [real p I wf s t hn vs vt hne,ideal p s t hn vs vt hne] at sec
  have sq : (d-i)^2 ≤ (HashExtensionProbe.budget (queryLength p) p.outLen : ℝ)/2^p.secBits := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]; exact le_trans sec budget
  have gap := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq_eq_abs] at gap
  have le : prob (pairLaw p I s t) (·=true) ≤ d := by
    unfold d
    rw [pair_eq,pair_eq,CarterWegman.prob_true,CarterWegman.prob_true]
    apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    apply Probability.PMF.map_true_mono
    intro k hk win
    exact decide_eq_true (he k (BitString.length_of_mem_support_uniformList hk) s t vs vt
      (chooseBlock p.blockLen s t) (length_choose ..) (of_decide_eq_true win))
  change _ ≤ _+i
  linarith [le_abs_self (d-i)]

/-- Malformed, repeated, or oversized pairs have zero collision success. -/
noncomputable def check (p : Params) (I : Impl PRF.sig) (s t : Msg) : PMF Bool := open Classical in
  if admissible p s ∧ admissible p t ∧ s ≠ t then pairLaw p I s t else PMF.pure false

theorem collision_bound (p : Params) (I : Impl PRF.sig) (hn : 0<p.blockLen)
    (wf : WellFormed p I) (hs : PrefixFreeSecure p I) (he : extendable p I) (D : PMF (Msg × Msg)) :
    prob (D.bind fun st => check p I st.1 st.2) (·=true) ≤ errorBound p := by
  have pos : 0 ≤ errorBound p := by unfold errorBound; positivity
  apply HashPrediction.mix_le _ _ _ pos
  rintro ⟨s,t⟩
  unfold check
  split
  next h => exact pair_bound p I hn wf hs he s t h.1 h.2.1 h.2.2
  next => simpa [CarterWegman.prob_true] using pos

end Foundations.HashExtensionPair
