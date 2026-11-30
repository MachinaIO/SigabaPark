import Definitions.Def_Foundations_IndexedParityTape
import Definitions.Def_Foundations_HashIndexedXor

/-! # Real and ideal probabilities of the scheduled XOR test -/
namespace Foundations.IndexedParityLaw
open SigabaNeo Cslib PRFOutputBlocks IndexedParityTape
open scoped ENNReal

noncomputable def block (p : PRF.Params) (I : Impl PRF.sig) (k : Word) (a : Fin p.inLen → Bool) : Blk p.outLen :=
  PRF.wordFun p.outLen (CarterWegmanPoly.eval_pure p I k (PRF.funWord a)).choose

theorem eval_block (p : PRF.Params) (I : Impl PRF.sig) (wf : PRF.WellFormed p I)
    (k : Word) (hk : k.length=p.keyLen) (a : Fin p.inLen → Bool) :
    PRF.eval p I k (PRF.funWord a) = PMF.pure (PRF.funWord (block p I k a)) := by
  let H := CarterWegmanPoly.eval_pure p I k (PRF.funWord a)
  have mem (D : PMF Word) (w : Word) (eq : D = PMF.pure w) : w ∈ D.support := by simp [eq]
  have len := wf k _ hk (PRF.funWord_length a) H.choose (mem _ _ H.choose_spec)
  rw [H.choose_spec]
  apply congrArg PMF.pure
  change H.choose = PRF.funWord (PRF.wordFun p.outLen H.choose)
  rw [←len,PRF.funWord_wordFun]

theorem replyList (p : PRF.Params) (I : Impl PRF.sig) (wf : PRF.WellFormed p I)
    (k : Word) (hk : k.length=p.keyLen) (xs : List (Fin p.inLen → Bool)) :
    collect p (PRF.eval p I k) (xs.map PRF.funWord) = PMF.pure (xs.flatMap (PRF.funWord ∘ block p I k)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [collect,PRF.evalOracle,PRF.funWord_length,eval_block p I wf k hk a,ih]

noncomputable def test (p : PRF.Params) (t : ℕ) := machine (params 0 p t) p.outLen t

theorem real (p : PRF.Params) (I : Impl PRF.sig) (wf : PRF.WellFormed p I)
    (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) :
    (test p t).acceptProb (generated 0 p I t e) =
      prob (uniformWord p.keyLen) (fun k => ∑ i, block p I k (e i) = 0) := by
  let K := uniformWord p.keyLen
  let v := fun k => (List.ofFn fun i => block p I k (e i)).sum
  have law : (generated 0 p I t e).bind (test p t).run = K.map (fun k => [decide (v k=0)]) := by
    unfold generated
    rw [PMF.bind_bind,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    have hr := replyList p I wf k (BitString.length_of_mem_support_uniformList hk) (List.ofFn e)
    rw [List.map_ofFn] at hr
    change collect p (PRF.eval p I k) (points e) = _ at hr
    rw [hr,PMF.pure_map,PMF.pure_bind]
    simpa only [test,List.flatMap_map,List.map_ofFn,Function.comp_def,v,List.flatMap_def] using
      machine_run (params 0 p t) _ t rfl (fun i => block p I k (e i))
  unfold Machine.acceptProb
  rw [law]
  unfold prob
  rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  simp [K,v,Set.preimage,List.sum_ofFn]

theorem ideal (p : PRF.Params) (t : ℕ) (ht : 0<t) :
    (test p t).acceptProb (PRG.idealInstance (params 0 p t)) = 1/(2:ℝ)^p.outLen := by
  classical
  let n := p.outLen
  let U := Probability.PMF.uniformOfFintype (Fin t → Blk n)
  let d := HashIndexedXor.sumHom (Y := Blk n) (Finset.univ : Finset (Fin t))
  have onto : Function.Surjective d := fun b => ⟨Pi.single ⟨0,ht⟩ b,by simp [d,HashIndexedXor.sumHom,Pi.single_apply]⟩
  have dist := Probability.PMF.uniformOfFintype_map_addHom d onto
  have changeU : uniformWord (t*n) = U.map (fun f => (List.ofFn f).flatMap PRF.funWord) := by
    have eq := Probability.PMF.uniformOfFintype_map_equiv (flattenEquiv t n)
    change (Probability.PMF.uniformOfFintype _).map PRF.funWord = _
    rw [← eq,PMF.map_comp]
    apply congrArg (fun g => U.map g)
    funext f
    simp [Function.comp_def,flatten_eq,List.flatMap_def,List.map_ofFn]
  have law : (PRG.idealInstance (params 0 p t)).bind (test p t).run =
      (U.map d).map (fun b => [decide (b=0)]) := by
    unfold PRG.idealInstance
    change ((uniformWord (t*n)).map _).bind _ = _
    rw [changeU,PMF.bind_map,PMF.bind_map,PMF.map_comp,←PMF.bind_pure_comp]
    apply congrArg (PMF.bind U)
    funext f
    simpa [test,n,d,HashIndexedXor.sumHom,List.sum_ofFn] using machine_run (params 0 p t) p.outLen t rfl f
  unfold Machine.acceptProb
  rw [law,dist,←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  have setEq : (fun b : Blk n => [decide (b=0)]) ⁻¹' {[true]} = {0} := by ext b; simp
  rw [setEq,PMF.toOuterMeasure_apply_singleton,Probability.PMF.uniformOfFintype_apply]
  simp [n,one_div]

end Foundations.IndexedParityLaw
