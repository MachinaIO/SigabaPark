import Definitions.Def_Foundations_GeneralLamportNativeInversion
/-! A sharpened union bound that counts only valid fresh forgeries at each planted
coordinate. The clocked extractor consequently needs to recover a word only on
these witnesses, even when the native forger emits arbitrarily long junk. -/
namespace Foundations.GeneralLamport.Native.RedGain
open SigabaNeo Cslib Turing Position
open scoped ENNReal

def exposed (a : Config) (ys : Idx a → W) (j : Idx a) (r : W×Log) : Prop :=
  ∃ m σ : W, encodeTuple [m,σ]=r.1 ∧ Signature.IsMsg a.q m ∧ j∈a.P m ∧
    Accepts a.p.outLen a.f (a.targets (List.ofFn ys) m) σ

theorem success (a : Config) (ys : Idx a→W) (j : Idx a) (r : W×Log) (h : exposed a ys j r) :
    Inversion.win a (ys j) (post a j r.1)=true := by
  obtain ⟨m,σ,ho,hm,hj,ha⟩ := h
  have hd : decodeArgs 2 r.1=some [m,σ] := ho ▸ Lamport.decodeArgs_encodeTuple [m,σ]
  simpa [Inversion.win,post,hd] using extracts _ _ _ _ _ ha _ hj

theorem score_hit (a : Config) (ys : Idx a → W) (r : W × Log) (hi : inv a r.2)
    (hs : score a (List.ofFn ys) r=true) : ∃ j,¬bad a j r.2 ∧ exposed a ys j r := by
  classical
  unfold score at hs
  split at hs
  · rename_i m σ hd
    obtain ⟨hm,ha,hfresh⟩ := of_decide_eq_true hs
    let query := r.2.head?.map Prod.fst
    have hq : ∀ q∈query,Signature.IsMsg a.q q := by
      intro q h;obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
      exact hi.2 e (List.mem_of_mem_head? he)
    have hne : query≠some m := by
      intro h
      obtain ⟨e,he,hm'⟩ := Option.map_eq_some_iff.mp h
      exact hfresh (List.mem_map.mpr ⟨e,List.mem_of_mem_head? he,hm'⟩)
    obtain ⟨j,hj,havoid,hw,he⟩ := fresh_extract a query m σ ys hm hq hne ha
    refine ⟨j,?_,m,σ,(EtM.decodeArgs_some hd).2,hm,hj,ha⟩
    rintro ⟨e,hem,huses⟩
    have hh : r.2.head?=some e := by
      have hn := hi.1
      cases hr : r.2 with
      | nil => simp [hr] at hem
      | cons e' rest =>
        have : rest=[] := by rw [hr] at hn;simp at hn;assumption
        subst rest
        simp [hr] at hem
        simp [hem]
    exact havoid (by simpa [query,hh,GeneralLamport.revealed] using huses)
  · simp at hs

theorem position_bound (a : Config) (A : Machine 1) (xs : Idx a → W) :
    let ys := a.f ∘ xs
    (tableGame a A (List.ofFn xs)) true ≤ ∑ j : Idx a,
      (play a A ys (withheld a xs j)).toOuterMeasure
        {r | exposed a ys j r} := by
  classical
  let ys := a.f ∘ xs
  let real := play a A ys (answer a xs)
  have hmap : (List.ofFn xs).map a.f=List.ofFn ys := by simp [ys,List.map_ofFn]
  have eq : tableGame a A (List.ofFn xs)=real.map (score a (List.ofFn ys)) := by
    unfold tableGame;rw [hmap];rfl
  rw [eq,PMF.map_apply]
  simp only [PMF.toOuterMeasure_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply tsum_le_tsum
  intro r
  by_cases hv : score a (List.ofFn ys) r=true
  · by_cases hr : r∈real.support
    · have hi := ProbOracleComp.runWith_invariant _ (inv a) (inv_step a _) _ [] ⟨by simp,by simp⟩ r.1 r.2 hr
      obtain ⟨j,hj⟩ := score_hit a ys r hi hv
      have hs : real r=(play a A ys (withheld a xs j)) r := (identical a xs j).run_apply _ _ r.1 r.2 hj.1
      simp only [hv,ite_true]
      apply le_trans _ (Finset.single_le_sum (f := fun j : Idx a =>
        Set.indicator {r : W × Log | exposed a ys j r}
          (play a A ys (withheld a xs j)) r) (fun _ _ => zero_le) (Finset.mem_univ j))
      exact hs.le.trans_eq (Set.indicator_of_mem (s := {v : W × Log | exposed a ys j v}) hj.2 _).symm
    · simp [hv,(PMF.apply_eq_zero_iff _ _).mpr hr]
  · simp [hv]


open Classical in
noncomputable def sim (a : Config) (A : Machine 1) (j : Idx a) (xs : Idx a→W) :=
  (play a A (a.f ∘ xs) (withheld a xs j)).map (fun r => decide (exposed a (a.f ∘ xs) j r))

theorem sim_apply (a : Config) (A : Machine 1) (j : Idx a) (xs : Idx a→W) :
    sim a A j xs true=(play a A (a.f ∘ xs) (withheld a xs j)).toOuterMeasure {r | exposed a (a.f ∘ xs) j r} := by
  rw [← PMF.toOuterMeasure_apply_singleton,sim,PMF.toOuterMeasure_map_apply]
  congr 1;ext r;simp

noncomputable def game (a : Config) (A : Machine 1) (j : Idx a) :=
  (Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind fun t => sim a A j (Hybrid.words a t)

theorem bound (a : Config) (A : Machine 1) : Hybrid.ideal a A true ≤ ∑ j : Idx a,game a A j true := by
  classical
  simp only [Hybrid.ideal,game,PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply tsum_le_tsum
  intro t
  dsimp only
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ zero_le
  simpa only [sim_apply,Function.comp_apply] using position_bound a A (Hybrid.words a t)
end Foundations.GeneralLamport.Native.RedGain
