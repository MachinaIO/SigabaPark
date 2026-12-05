import Definitions.Def_Foundations_SubsetSumCompiled

/-! Average the finite choices before sampling the public instance, and
fix a single bounded inverter attaining at least that average. -/
namespace Foundations.SubsetSumFixedSearch
open SigabaNeo Cslib Cslib.Probability.PMF
open SubsetSumProjection SubsetSumDecoder SubsetSumDyadic SubsetSumUnits SubsetSumCompiled
open scoped BigOperators
variable {n q : ℕ} [NeZero q]

noncomputable def game (w n q : ℕ) [NeZero q] (B : Machine) :=
  (uniformOfFintype (Weights n q)).bind fun a => (uniformOfFintype (BitString n)).bind (test w B a)

theorem order (w : ℕ) (A : Machine) (k t : ℕ) :
    (uniformOfFintype (Weights n q)).bind (trial w A k t) =
    (seeds n q k t A.time).bind (fun s => game w n q (machine w A k s.2.1 s.1 s.2.2)) := by
  let B := fun s : Seed n q k A.time => machine w A k s.2.1 s.1 s.2.2
  let μ := seeds n q k t A.time
  let X := uniformOfFintype (BitString n)
  let W := uniformOfFintype (Weights n q)
  have split (a : Weights n q) : trial w A k t a =
      X.bind (fun x => μ.bind (fun s => test w (B s) a x)) := rfl
  calc
    _ = W.bind (fun a => X.bind (fun x => μ.bind (fun s => test w (B s) a x))) :=
      congrArg W.bind (funext split)
    _ = W.bind (fun a => μ.bind (fun s => X.bind (test w (B s) a))) :=
      congrArg W.bind (funext fun _ => PMF.bind_comm X μ _)
    _ = _ := PMF.bind_comm W μ _

theorem select {α : Type} [Fintype α] [Nonempty α] (μ : PMF α) (f : α → PMF Bool) :
    ∃ s, ((μ.bind f) true).toReal ≤ (f s true).toReal := by
  classical
  obtain ⟨s,_,hm⟩ := Finset.exists_max_image Finset.univ (fun s => f s true) Finset.univ_nonempty
  refine ⟨s,ENNReal.toReal_mono (PMF.apply_ne_top (f s) true) ?_⟩
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' j, μ j * f s true := by
      apply ENNReal.tsum_le_tsum
      intro j; gcongr; exact hm j (Finset.mem_univ _)
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem fix_average (w : ℕ) (A : Machine) (k t : ℕ) :
    ∃ s : Seed n q k A.time, (𝔼 a : Weights n q, (trial w A k t a true).toReal) ≤
      (game w n q (machine w A k s.2.1 s.1 s.2.2) true).toReal := by
  obtain ⟨s,hs⟩ := select (seeds n q k t A.time) (fun s => game w n q (machine w A k s.2.1 s.1 s.2.2))
  refine ⟨s,?_⟩
  have h := congrArg (fun p : PMF Bool => (p true).toReal) (order (n:=n) (q:=q) w A k t)
  exact (toReal_uniformOfFintype_bind_apply (trial w A k t) true).symm.le.trans (h.le.trans hs)

theorem exists_inverter (hq : SmallUnits n q) (w : ℕ) (hw : 2*q≤2^w) (A : Machine) (δ : ℝ) (hδ : 0<δ)
    (k t : ℕ) (hk : 0<k) (hs : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    let real := (uniformOfFintype (BitString n)).bind (planted (q := q))
    let ideal := uniformOfFintype (Instance n q)
    ∃ B : Machine, B.cost ≤ costBound w n k A ∧
      (|A.acceptProb (real.map (enc w))-A.acceptProb (ideal.map (enc w))|/(2*(n+1))-δ)/8 - bias n q t ≤
        (game w n q B true).toReal := by
  intro real ideal
  obtain ⟨s,hs'⟩ := fix_average (n:=n) (q:=q) w A k t
  exact ⟨machine w A k s.2.1 s.1 s.2.2,SubsetSumCompiled.cost w A k s.2.1 s.1 s.2.2,
    (reduction hq w hw A δ hδ k t hk hs).trans hs'⟩

end Foundations.SubsetSumFixedSearch
