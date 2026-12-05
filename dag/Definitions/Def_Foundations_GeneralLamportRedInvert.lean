import Definitions.Def_Foundations_GeneralLamportRedOutput
import Definitions.Def_Foundations_GeneralLamportRedGain
import Definitions.Def_Foundations_GeneralLamportRedPlant

/-! Realization of the planted-image reduction. Only the extractor's behavior
on accepting fresh forgeries enters the lower bound on inversion success. -/
namespace Foundations.GeneralLamport.Native.RedInvert
open SigabaNeo SigabaNeo.Inline Cslib GGMHM GlueP
open Position Hybrid
open RedScore (pk)
open scoped ENNReal

noncomputable def processor (a : Config) (A : Machine 1) (j : Idx a) :=
  (RedPlant.machine a j).M.andThenLin ((RedInline.machine a (some j) A).andThenLin (RedOutput.finish a j).M)

theorem ofFn_set {n : ℕ} (f : Fin n→W) (j : Fin n) (y : W) :
    (List.ofFn f).set j.val y=List.ofFn (Function.update f j y) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have H : i<n := by simpa using hj
  by_cases h : (⟨i,H⟩ : Fin n)=j
  · obtain rfl := h;simp
  · have ne : i≠j.val := fun eq => h (Fin.ext eq)
    simp [List.getElem_set,Function.update_apply,h,ne,Ne.symm ne]

noncomputable def trial (a : Config) (A : Machine 1) (j : Idx a) (y : W) (t : Hybrid.Table a) :=
  let xs := words a t
  let ys := Function.update (a.f ∘ xs) j y
  let pub := pk a (List.ofFn ys)
  (play a A ys (withheld a xs j)).bind (fun r =>
    (RedOutput.finish a j).M.run (pairOut r.1 (RedInline.enc pub (List.ofFn xs) r.2)))

theorem pub_bound (a : Config) (xs : Idx a→W) (hx : ∀ i,(xs i).length=a.p.outLen)
    (j : Idx a) (y : W) (hy : y.length=a.p.outLen) :
    (pk a (List.ofFn (Function.update (a.f ∘ xs) j y))).length≤RedHandler.pubLimit a := by
  apply (RedDistinguish.skey a _ (by simp) _).le
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  by_cases h : i=j <;> simp [Function.update_apply,h,hy,a.images _ (hx i)]

theorem eval_chain {α β : Type} (M B C : Machine) (y : W) (d : PMF α) (init : α→W)
    (sim : α→PMF β) (pack : α→β→W) (hm : M.run y=d.map init)
    (hb : ∀ t,B.run (init t)=(sim t).map (pack t)) :
    (M.andThenLin (B.andThenLin C)).run y=d.bind (fun t => (sim t).bind (fun r => C.run (pack t r))) := by
  rw [Machine.run_andThenLin,hm,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro t _
  simp only [Function.comp_apply,Machine.run_andThenLin,hb,PMF.bind_map];rfl

theorem run (a : Config) (A : Machine 1) (j : Idx a) (y : W) (hy : y.length=a.p.outLen) :
    (processor a A j).run y=(Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind (trial a A j y) := by
  let pub := fun t : Hybrid.Table a => pk a (List.ofFn (Function.update (a.f ∘ words a t) j y))
  let sim := fun t : Hybrid.Table a => play a A (Function.update (a.f ∘ words a t) j y) (withheld a (words a t) j)
  let init := fun t : Hybrid.Table a => RedInline.enc (pub t) (List.ofFn (words a t)) []
  let pack := fun (t : Hybrid.Table a) (r : W×Log) => pairOut r.1 (RedInline.enc (pub t) (List.ofFn (words a t)) r.2)
  apply eval_chain _ _ _ _ _ init sim pack
  · rw [RedPlant.machine_run a j y hy];simp only [ofFn_set];rfl
  · intro t
    have hw (i : Idx a) : (words a t i).length=a.p.outLen := PRF.funWord_length _
    exact RedInline.run a (some j) A _ hw (pub t) (pub_bound a _ hw j y hy)

open Classical in
theorem dominated {α : Type} (d : PMF α) (good : α→Prop) (M : α→PMF W) (win : W→Bool)
    (h : ∀ r∈d.support,good r → ∃ w,M r=PMF.pure w ∧ win w=true) :
    (d.map (fun r => decide (good r))) true ≤ ((d.bind M).map win) true := by
  rw [PMF.map_bind,PMF.bind_apply,PMF.map_apply]
  apply tsum_le_tsum
  intro r
  by_cases g : good r
  · by_cases hr : r∈d.support
    · obtain ⟨w,hm,hw⟩ := h r hr g
      simp [g,hm,PMF.pure_map,PMF.pure_apply,hw]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]
  · simp [g]

theorem exchange (a : Config) (A : Machine 1) (j : Idx a) (t : Hybrid.Table a) (x : Bits a) :
    RedGain.sim a A j (words a (Function.update t j x)) true ≤
      ((trial a A j (a.f (PRF.funWord x)) t).map (Inversion.win a (a.f (PRF.funWord x)))) true := by
  let xs := words a t
  let y := a.f (PRF.funWord x)
  let ys := Function.update (a.f ∘ xs) j y
  have hw (i : Idx a) : (xs i).length=a.p.outLen := PRF.funWord_length _
  have hy : y.length=a.p.outLen := a.images _ (PRF.funWord_length _)
  have he : words a (Function.update t j x)=Function.update xs j (PRF.funWord x) := by
    funext i;by_cases eq : i=j <;> simp [xs,words,Function.comp_def,Function.update_apply,eq]
  have hp : a.f ∘ Function.update xs j (PRF.funWord x)=ys := by
    funext i;by_cases eq : i=j <;> simp [ys,y,Function.comp_def,Function.update_apply,eq]
  rw [RedGain.sim,he,hp,unseen]
  apply dominated
  intro r hr h
  obtain ⟨m,σ,eq,hm,hj,ha⟩ := h
  have inv := RedDistinguish.kept a A (withheld a xs j) (pk a (List.ofFn ys)) r hr
  have st := RedInline.enc_le a _ (pub_bound a _ hw j y hy) _ hw _ inv
  refine ⟨extractWord (a.P m) j σ,?_,?_⟩
  · change (RedOutput.finish a j).M.run (pairOut r.1 (RedInline.enc _ _ _))=_
    rw [← eq];exact RedOutput.extract a j ys _ _ _ st hm hj ha
  · have ok := extracts _ _ _ _ _ ha _ hj
    have hyj : ys j=y := Function.update_self ..
    simpa [Inversion.win,hyj] using ok

theorem game_le (a : Config) (A : Machine 1) (j : Idx a) :
    RedGain.game a A j true ≤
    IterOneWay.iowExp (Lamport.owParams a.level a.p.outLen) a.g (Ports.ow a (processor a A j)) true := by
  rw [Ports.ow_run,RedGain.game,← Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ : Hybrid.Table a => j) (fun _ _ => rfl) (fun t => RedGain.sim a A j (words a t)),PMF.bind_comm]
  simp only [run a A j _ (a.images _ (PRF.funWord_length _)),PMF.map_bind,PMF.bind_apply]
  apply tsum_le_tsum;intro x;apply mul_le_mul_of_nonneg_left _ zero_le
  apply tsum_le_tsum;intro t;apply mul_le_mul_of_nonneg_left _ zero_le
  exact exchange a A j t x

end Foundations.GeneralLamport.Native.RedInvert
