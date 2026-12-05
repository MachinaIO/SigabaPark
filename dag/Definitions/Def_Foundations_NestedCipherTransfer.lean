import Definitions.Def_Foundations_NestedCipherOuter

/-! Computational nesting under the equal-length condition at the hidden
layer. The first-stage distribution may include a chosen hidden position,
a message pair, retained state, and every disclosed key. -/
namespace Foundations.NestedCipherTransfer
open SigabaNeo Cslib Cslib.Probability.PMF Turing NestedCipherOuter CipherPredictions
abbrev Word := List Bool
structure Round where
  inner : List Word
  outer : List Word
  state : Word
  left : Word
  right : Word

def disclosure (r : Round) := encodeTuple (r.state :: (r.inner ++ r.outer))
def msg (r : Round) (b : Bool) := if b then r.right else r.left
noncomputable def visible (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine) (r : Round) (x : Word) :=
  (Cipher.cipherLaw p I x).bind (fun y => (layers p I r.outer y).bind (fun z => A.run (disclosure r++MultiTapeTM.frame z)))
noncomputable def game (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine) (μ : PMF Round) (b : Bool) :=
  μ.bind fun r => (layers p I r.inner (msg r b)).bind (visible p I A r)

theorem actual (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine) (μ : PMF Round) (b : Bool) :
    game p I A μ b = μ.bind fun r => (uniformWord p.keyLen).bind fun k =>
      (layers p I (r.inner++k::r.outer) (msg r b)).bind (fun z => A.run (disclosure r++MultiTapeTM.frame z)) := by
  apply congrArg μ.bind
  funext r
  simp only [layers_append,PMF.bind_bind,visible,Cipher.cipherLaw,layers]
  rw [PMF.bind_comm]
  apply congrArg _
  funext x
  simp [visible,Cipher.cipherLaw,PMF.bind_bind]

theorem one_le (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine) (r : Round) (x : Word) :
    (visible p I A r x [true]).toReal =
      (tester p I (disclosure r) A r.outer).acceptProb (Cipher.cipherLaw p I x) := by
  unfold Machine.acceptProb visible
  congr 2
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro y hy
  rw [Cipher.cipherLaw,PMF.mem_support_bind_iff] at hy
  obtain ⟨k,_,hy⟩ := hy
  exact (tester_run p I _ _ _ y (ElGamalR.length_enc_le _ _ _ _ _ hy)).symm

theorem mix_le {α : Type} (μ : PMF α) (f g : α → PMF Word) (E : ℝ) (hE : 0≤E)
    (h : ∀ a∈μ.support, (f a [true]).toReal ≤ (g a [true]).toReal+E) :
    ((μ.bind f) [true]).toReal ≤ ((μ.bind g) [true]).toReal+E := by
  have he (a) (ha : a∈μ.support) : f a [true] ≤ g a [true]+ENNReal.ofReal E := by
    simpa [ENNReal.toReal_add,ENNReal.toReal_ofReal hE] using
      (ENNReal.toReal_le_toReal ((f a).apply_ne_top _) (ENNReal.add_ne_top.mpr ⟨(g a).apply_ne_top _,ENNReal.ofReal_ne_top⟩)).mp
        (by simpa [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hE] using h a ha)
  have b : (μ.bind f) [true] ≤ (μ.bind g) [true]+ENNReal.ofReal E := by
    simp only [PMF.bind_apply]
    calc
      _ ≤ ∑' a, μ a*(g a [true]+ENNReal.ofReal E) := by
        apply ENNReal.tsum_le_tsum
        intro a
        by_cases ha : a∈μ.support
        · gcongr; exact he a ha
        · simp [(μ.apply_eq_zero_iff a).2 ha]
      _ = _ := by simp only [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,μ.tsum_coe,one_mul]
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(μ.bind g).apply_ne_top _,ENNReal.ofReal_ne_top⟩) b
  rw [ENNReal.toReal_add ((μ.bind g).apply_ne_top _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hE] at hh
  exact hh

noncomputable def error (p : Cipher.Params) (I : Impl Cipher.sig) (U n L : ℕ) (A : Machine) :=
  Real.sqrt ((CipherFixedQuery.factor I L : ℝ)*testerCost p I U n A/2^p.secBits)

theorem point (p : Cipher.Params) (I : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p I) (A : Machine)
    (r : Round) (U n L : ℕ) (hu : (disclosure r).length≤U) (hn : r.outer.length≤n)
    (hk : ∀ k∈r.outer, k.length=p.keyLen) (x y : Word) (hx : Cipher.IsMsg p x) (hy : Cipher.IsMsg p y)
    (hl : x.length=y.length) (hL : x.length≤L) :
    |(visible p I A r x [true]).toReal-(visible p I A r y [true]).toReal| ≤ error p I U n L A := by
  rw [one_le,one_le]
  apply (CipherFixedQuery.pointwise p I hs x y hx hy hl _).trans
  apply Real.sqrt_le_sqrt
  have hf : CipherFixedQuery.factor I x.length≤CipherFixedQuery.factor I L := by
    unfold CipherFixedQuery.factor QFetchU.factor
    gcongr
  have ht := tester_cost p I (disclosure r) A r.outer hk U hu
  have hh : 1≤500000*layerCost p I := by
    have hc := (I.machine Cipher.Alg.enc).one_le_cost
    apply Nat.succ_le_of_lt
    have hp : 0 < (I.machine Cipher.Alg.enc).cost := hc
    unfold layerCost packCost NextBitForward.adapterBudget
    positivity
  have hc := ht.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hh hn))
  gcongr <;> exact_mod_cast (by first | exact hf | exact hc)

structure Regular (p : Cipher.Params) (I : Impl Cipher.sig) (μ : PMF Round) (U n L : ℕ) : Prop where
  header : ∀ r∈μ.support, (disclosure r).length≤U
  depth : ∀ r∈μ.support, r.outer.length≤n
  keys : ∀ r∈μ.support, ∀ k∈r.outer, k.length=p.keyLen
  legal : ∀ r∈μ.support, ∀ x∈(layers p I r.inner r.left).support, ∀ y∈(layers p I r.inner r.right).support,
    Cipher.IsMsg p x ∧ Cipher.IsMsg p y ∧ x.length=y.length ∧ x.length≤L

theorem transfer (p : Cipher.Params) (I : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p I) (A : Machine)
    (μ : PMF Round) (U n L : ℕ) (h : Regular p I μ U n L) :
    |(game p I A μ false [true]).toReal-(game p I A μ true [true]).toReal| ≤ error p I U n L A := by
  let E := error p I U n L A
  have hE : 0≤E := Real.sqrt_nonneg _
  have bound (b : Bool) : (game p I A μ b [true]).toReal ≤ (game p I A μ (!b) [true]).toReal+E := by
    apply mix_le _ _ _ _ hE
    intro r hr
    let f := visible p I A r
    let X := layers p I r.inner (msg r b)
    let Y := layers p I r.inner (msg r (!b))
    have one (x) (hx : x∈X.support) (y) (hy : y∈Y.support) :
        (f x [true]).toReal ≤ (f y [true]).toReal+E := by
      cases b
      · obtain ⟨lx,ly,eq,le⟩ := h.legal r hr x hx y hy
        linarith [(abs_le.mp (point p I hs A r U n L (h.header r hr) (h.depth r hr) (h.keys r hr) x y lx ly eq le)).2]
      · obtain ⟨ly,lx,eq,le⟩ := h.legal r hr y hy x hx
        linarith [(abs_le.mp (point p I hs A r U n L (h.header r hr) (h.depth r hr) (h.keys r hr) y x ly lx eq le)).1]
    change ((X.bind f) [true]).toReal ≤ ((Y.bind f) [true]).toReal+E
    rw [←PMF.bind_const X (Y.bind f)]
    apply mix_le _ _ _ _ hE
    intro x hx
    rw [←PMF.bind_const Y (f x)]
    exact mix_le Y _ _ _ hE (one x hx)
  have h₀ := bound false
  have h₁ := bound true
  simp only [Bool.not_false,Bool.not_true] at h₀ h₁
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Foundations.NestedCipherTransfer
