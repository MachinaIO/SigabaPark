import Definitions.Def_Foundations_PermutationDomains
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
/-! Transcript replay, equiprobable restriction fibers and the good-transcript comparison for Attack Game 4.5. -/
namespace Foundations.PermutationDomains
variable {I X U V : Type} [Fintype I] [Fintype X] [DecidableEq X]
private abbrev R (I X : Type) (D : I → Type) := (i : I) → D i ↪ X
private def restrict {D : I → Type} (base : R I X D) (s : Tables I X) : R I X D :=
  fun i => (base i).trans (s i).toEmbedding
private theorem fiber {D : I → Type} [∀ i, Fintype (D i)] (base a : R I X D) :
    Nat.card {s : Tables I X // restrict base s = a} * Nat.card (R I X D) =
      Nat.card (Tables I X) := by
  classical
  let F (b : R I X D) := {s : Tables I X // restrict base s = b}
  have eqc (b : R I X D) : Fintype.card (F a) = Fintype.card (F b) := by
    choose σ hσ using fun i => Equiv.Perm.exists_extending_pair (a i) (b i)
      (a i).injective (b i).injective
    let move : Tables I X ≃ Tables I X :=
      Equiv.piCongrRight (fun i => Equiv.equivCongr (Equiv.refl X) (σ i))
    apply Fintype.card_congr (move.subtypeEquiv ?_)
    intro s
    constructor
    · intro h
      funext i
      apply Function.Embedding.ext
      intro x
      change σ i ((restrict base s i) x) = (b i) x
      rw [h,hσ]
    · intro h
      funext i
      apply Function.Embedding.ext
      intro x
      apply (σ i).injective
      rw [hσ]
      exact congrArg (fun e : R I X D => (e i) x) h
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (restrict base))
  simp only [Fintype.card_sigma] at hc
  simp only [← Nat.card_eq_fintype_card] at eqc hc
  change (∑ b, Nat.card (F b)) = _ at hc
  change Nat.card (F a) * Nat.card (R I X D) = _
  simpa only [← eqc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    ← Nat.card_eq_fintype_card, Nat.mul_comm] using hc

omit [Fintype X] [DecidableEq X] in
private theorem valid (ask : Ask U X) (s : Tables U X) (q : ℕ) :
    ∀ u a b, (u,a,b) ∈ log ask s q → s u a = b := by
  induction q with
  | zero => simp [log]
  | succ q ih =>
    intro u a b
    simp only [log]
    split
    · apply ih
    · rename_i cmd h
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · rcases cmd with ⟨v,d,z⟩
        cases d <;> simp [step] at h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> simp
      · exact ih _ _ _ h

theorem replay (ask : Ask U X) (s r : Tables U X) (q : ℕ) :
    log ask r q = log ask s q ↔ ∀ u a b, (u,a,b) ∈ log ask s q → r u a = b := by
  constructor
  · intro h
    rw [← h]
    exact valid ask r q
  · induction q with
    | zero => simp [log]
    | succ q ih =>
      intro h
      have tail : ∀ u a b, (u,a,b) ∈ log ask s q → r u a = b := by
        intro u a b hm
        apply h
        cases hc : ask (log ask s q) <;> simp [log,hc,hm]
      simp only [log, ih tail]
      split
      · rfl
      · rename_i cmd hc
        congr 1
        rcases cmd with ⟨u,d,z⟩
        cases d with
        | false =>
          have hs := h u z (s u z) (by simp [log,hc,step])
          simp [step,hs]
        | true =>
          have hs := h u ((s u).symm z) z (by simp [log,hc,step])
          simp only [step, ite_true, Prod.mk.injEq, true_and, and_true]
          exact (r u).injective (by simpa using hs.symm)

private abbrev Dm {U X : Type} (t : List (Entry U X)) (u : U) :=
  {x : X // ∃ y, (u,x,y) ∈ t}

private abbrev Grouped {U V X : Type} (f : U → V) (t : List (Entry U X)) (v : V) :=
  (u : {i // f i = v}) × Dm t u.val

private def projection (f : U → V) (t : List (Entry U X)) (v : V)
    (s : Tables U X) (out : Bool) (a : Grouped f t v) : X :=
  if out then s a.1.val a.2.val else a.2.val

private theorem projection_inj (f : U → V) (ask : Ask U X) (s : Tables U X) (q : ℕ)
    (hg : ¬ Bad f (log ask s q)) (v : V) (out : Bool) :
    Function.Injective (projection f (log ask s q) v s out) := by
  intro ⟨⟨u,hu⟩,⟨a,ha⟩⟩ ⟨⟨w,hw⟩,⟨c,hc⟩⟩ he
  obtain ⟨b,hb⟩ := ha
  obtain ⟨d,hd⟩ := hc
  obtain rfl := valid ask s q _ _ _ hb
  obtain rfl := valid ask s q _ _ _ hd
  have hh : a = c ∨ s u a = s w c := by cases out <;> simp_all [projection]
  have huw : u = w := by
    by_contra hn
    exact hg ⟨u,w,a,_,c,_,hb,hd,hn,hu.trans hw.symm,hh⟩
  subst w
  have hac := hh.elim id (fun h => (s u).injective h)
  subst c
  rfl

private theorem point [Fintype U] [Fintype V] (f : U → V) (ask : Ask U X) (s : Tables U X)
    (q : ℕ) (hg : ¬ Bad f (log ask s q)) :
    (Nat.card {r : Tables U X // log ask r q = log ask s q} : ℝ) / Nat.card (Tables U X) ≤
    (Nat.card {p : Tables V X // log ask (fun u => p (f u)) q = log ask s q} : ℝ) /
      Nat.card (Tables V X) := by
  classical
  let t := log ask s q
  let ds : R U X (Dm t) := fun u => ⟨Subtype.val,Subtype.val_injective⟩
  let ys := restrict ds s
  let dg : R V X (Grouped f t) := fun v =>
    ⟨projection f t v s false, projection_inj f ask s q hg v false⟩
  let yg : R V X (Grouped f t) := fun v =>
    ⟨projection f t v s true, projection_inj f ask s q hg v true⟩
  let : ∀ u, Fintype (Dm t u) := fun _ => Fintype.ofFinite _
  let : ∀ v, Fintype (Grouped f t v) := fun _ => Fintype.ofFinite _
  have hs (r : Tables U X) : log ask r q = t ↔ restrict ds r = ys := by
    rw [replay]
    constructor
    · intro h
      funext u
      apply Function.Embedding.ext
      intro ⟨a,b,hb⟩
      exact (h _ _ _ hb).trans (valid ask s q _ _ _ hb).symm
    · intro he u a b hb
      let x : Dm t u := ⟨a,b,hb⟩
      exact (congrArg (fun z : R U X (Dm t) => z u x) he).trans (valid ask s q _ _ _ hb)
  have hc (p : Tables V X) : log ask (fun u => p (f u)) q = t ↔ restrict dg p = yg := by
    rw [replay]
    constructor
    · intro h
      funext v
      apply Function.Embedding.ext
      intro ⟨⟨u,hu⟩,a,b,hb⟩
      subst v
      exact (h _ _ _ hb).trans (valid ask s q _ _ _ hb).symm
    · intro he u a b hb
      let x : Grouped f t (f u) := ⟨⟨u,rfl⟩,⟨a,b,hb⟩⟩
      exact (congrArg (fun z : R V X (Grouped f t) => z (f u) x) he).trans (valid ask s q _ _ _ hb)
  let res (z : R V X (Grouped f t)) : R U X (Dm t) := fun u =>
    (⟨fun x => ⟨⟨u,rfl⟩,x⟩, fun _ _ h => by simpa using h⟩ :
      Dm t u ↪ Grouped f t (f u)).trans (z (f u))
  have hi : Function.Injective res := by
    intro a b he
    funext v
    apply Function.Embedding.ext
    intro ⟨⟨u,hu⟩,x⟩
    subst v
    exact congrArg (fun z : R U X (Dm t) => z u x) he
  have hsize := Nat.card_le_card_of_injective res hi
  have h1 := fiber ds ys
  have h2 := fiber dg yg
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hs)] at h1
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hc)] at h2
  apply (div_le_div_iff₀ (by exact_mod_cast (Nat.card_pos : 0 < Nat.card (Tables U X)))
    (by exact_mod_cast (Nat.card_pos : 0 < Nat.card (Tables V X)))).mpr
  rw [← h1, ← h2]
  exact_mod_cast (show _ ≤ _ by
    calc
      _ = Nat.card {r : Tables U X // log ask r q = t} *
          Nat.card {p : Tables V X // log ask (fun u => p (f u)) q = t} * Nat.card (R V X (Grouped f t)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsize
      _ = _ := by ring)

theorem event_bound {T : Type} (μ ν : PMF T) (B : Set T)
    (good : ∀ x ∉ B, μ x ≤ ν x) (E : Set T) :
    |(μ.toOuterMeasure E).toReal - (ν.toOuterMeasure E).toReal| ≤
      (μ.toOuterMeasure B).toReal := by
  classical
  have finiteMass (p : PMF T) (A : Set T) : p.toOuterMeasure A ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top p A
  have oneSide (A : Set T) :
      (μ.toOuterMeasure A).toReal ≤ (ν.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal := by
    rw [← ENNReal.toReal_add (finiteMass _ _) (finiteMass _ _)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finiteMass _ _,finiteMass _ _⟩)
    simp only [PMF.toOuterMeasure_apply, ← tsum_add]
    apply tsum_le_tsum
    intro x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [Set.indicator_apply,a,b,good]
  have h₁ := oneSide E
  have h₂ := oneSide Eᶜ
  have h₃ := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ E
  have h₄ := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν E
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The deterministic separation inequality for every adaptive decision tree. -/
theorem separate [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (f : U → V) (ask : Ask U X) (q : ℕ) (test : List (Entry U X) → Prop) :
    |experiment id ask q test - experiment f ask q test| ≤ experiment id ask q (Bad f) := by
  classical
  let split := fun s : Tables U X => log ask s q
  let coal := fun p : Tables V X => log ask (fun u => p (f u)) q
  let μ := (Cslib.Probability.PMF.uniformOfFintype (Tables U X)).map split
  let ν := (Cslib.Probability.PMF.uniformOfFintype (Tables V X)).map coal
  have h (x : List (Entry U X)) (hx : ¬ Bad f x) : μ x ≤ ν x := by
    by_cases hr : ∃ s, split s = x
    · obtain ⟨s,rfl⟩ := hr
      apply (ENNReal.toReal_le_toReal (μ.apply_ne_top _) (ν.apply_ne_top _)).mp
      simpa only [μ,ν,Cslib.Probability.PMF.uniformOfFintype_map_apply,ENNReal.toReal_div,
        ENNReal.toReal_natCast, ← Nat.card_eq_fintype_card] using point f ask s q hx
    · have hz : μ x = 0 := (μ.apply_eq_zero_iff x).mpr (by
        intro hm
        simp only [μ,PMF.mem_support_map_iff] at hm
        obtain ⟨s,_,he⟩ := hm
        exact hr ⟨s,he⟩)
      simp [hz]
  have hb := event_bound μ ν {x | Bad f x} h {x | test x}
  simpa only [μ,ν,PMF.toOuterMeasure_map_apply,experiment,split,coal,id,Set.preimage_ofPred_eq] using hb

end Foundations.PermutationDomains

