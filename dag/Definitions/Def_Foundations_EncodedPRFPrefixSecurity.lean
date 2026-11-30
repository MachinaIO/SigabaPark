import Definitions.Def_Foundations_EncodedPRFPrefixGame

/-! # Theorem 6.8 at concrete security levels
The source cache is keyed by the original message. Its ideal oracle samples a
fresh uniform output on each first valid input and reuses it on repeats. -/
namespace Foundations.EncodedPRFPrefixGame
open SigabaNeo SigabaNeo.Tape Cslib EncodedPRFForward PrefixFreePRF
abbrev Raw := List (W × W)

noncomputable def source (b : W → Blocks) (g : Blocks → PMF W) (q : Fin 1 × W) (s : Raw) :
    PMF (W × Raw) :=
  if b q.2 = [] then PMF.pure ([],s) else
    match s.find? (fun e => decide (e.1 = q.2)) with
    | some e => PMF.pure (e.2,s)
    | none => (g (b q.2)).map fun y => (y,s++[(q.2,y)])

def represent (b : W → Blocks) (s : Raw) : Table := s.map fun e => (b e.1,e.2)

theorem represent_law (b : W → Blocks) (g : Blocks → PMF W)
    (inj : ∀ q v, b q ≠ [] → b q = b v → q = v) (A : Machine 1) (x : W) :
    (A.runWith (source b g) x []).map (fun r => (r.1,represent b r.2)) =
      A.runWith (ordinary b g) x [] := by
  apply Eq.symm
  apply Relay.runWith_stateMap (source b g) (ordinary b g) (represent b) _
    (A.machine.runOracle A.time x) []
  intro q s
  unfold ordinary source
  by_cases hv : b q.2 = []
  · simp [hv]
  · have cmp (e : W × W) : decide (b e.1 = b q.2) = decide (e.1 = q.2) := by
      congr 1
      exact propext ⟨fun h => (inj q.2 e.1 hv h.symm).symm,fun h => congrArg b h⟩
    simp only [if_neg hv,represent,List.find?_map]
    simp only [Function.comp_def,cmp]
    cases h : s.find? (fun e => decide (e.1 = q.2)) <;>
      simp [PMF.map_comp,Function.comp_def]

noncomputable def realGame (p : Params) (b : W → Blocks) (I : Impl PRF.sig) (A : Machine 1) :=
  (realFun p I).bind fun g => A.runWith (source b g) (paramsWord p) []
noncomputable def idealGame (p : Params) (b : W → Blocks) (A : Machine 1) :=
  A.runWith (source b (fun _ => uniformWord p.outLen)) (paramsWord p) []

theorem security (p : Params) (b : W → Blocks) (I : Impl PRF.sig)
    (hf : WellFormed p I) (hs : PrefixFreeSecure p I)
    (valid : ∀ w, b w ≠ [] → IsInput p (b w))
    (pf : ∀ w v, b w ≠ [] → b v ≠ [] → ¬ ProperPrefix (b w) (b v))
    (inj : ∀ q v, b q ≠ [] → b q = b v → q = v)
    (P : Prog 6) (A : Machine 1) (B : ℕ) (hl : P.LoopFree) (hc : P.CoinFree)
    (he : clean P (encodeTuple ∘ b) A.time)
    (hb : ∀ q : W, q.length ≤ A.time → (encodeTuple (b q)).length ≤ B) :
    IndistBits p.secBits (factor P A.time B p.outLen*A.cost)
      (outputsOne (realGame p b I A)) (outputsOne (idealGame p b A)) := by
  let R := reduction P A B p.outLen
  let rep := fun r : W × Raw => (r.1,represent b r.2)
  have law (G : PMF (Blocks → PMF W))
      (hG : ∀ g ∈ G.support, ∀ v, IsInput p v → ∀ y ∈ (g v).support, y.length ≤ p.outLen) :
      pfExp p G R =
        (G.bind fun g => A.runWith (source b g) (paramsWord p) []).map rep := by
    unfold pfExp
    rw [PMF.map_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro g hg
    exact (run_eq p b g (hG g hg) valid pf P A B hl hc he hb _).trans (represent_law b g inj A _).symm
  have real : pfExp p (realFun p I) R = (realGame p b I A).map rep := by
    apply law
    intro g hg v hv y hy
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact (hf k v (BitString.length_of_mem_support_uniformList hk) hv y hy).le
  have ideal : pfExp p (idealFun p) R = (idealGame p b A).map rep := by
    have h := law (idealFun p) (by
      intro g hg
      rw [idealFun,PMF.mem_support_pure_iff] at hg; subst g
      intro v _ y hy; exact (BitString.length_of_mem_support_uniformList hy).le)
    simpa [idealFun,idealGame] using h
  have obs (μ : PMF (W × Raw)) : outputsOne (μ.map rep) = outputsOne μ := by
    unfold outputsOne prob
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  have bound := hs R
  rw [real,ideal,obs,obs] at bound
  exact le_trans bound (by exact_mod_cast cost_le P A B p.outLen hl hc)

end Foundations.EncodedPRFPrefixGame
