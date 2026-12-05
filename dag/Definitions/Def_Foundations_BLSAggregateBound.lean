import Definitions.Def_Foundations_BLSAggregateSimulation
import CslibFrontier.Probability.PMF.UniformPoint

/-! # Adaptive aggregate forgery to certified co-CDH for both BLS variants -/
namespace Foundations.BLSAggregateBound
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSArithmetic
open BLSAggregateAccepted BLSAggregateSimulation BLSReference

variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

noncomputable def run (pop : Bool) (Q N : ℕ) (T : Transfer P) (A : Machine (if pop then 3 else 2))
    (pk : Key P) (u v : BasePoint) (c : I → Bool) (H : Hash (I:=I) P) (J : PopHash P) :=
  (A.runWith (simulate P code pop Q pk u v c H J) (install P pop pk u J) []).bind fun o =>
    BLSAggregateOutput.extract P code pop T N pk.val c H J o.1

open Classical in
theorem fixed (pop : Bool) (Q N : ℕ) (T : Transfer P) (hn : N<P.val.q)
    (A : Machine (if pop then 3 else 2)) (a b : Scalar P) (c : I → Bool) (H : Hash (I:=I) P) (J : PopHash P) :
    (((BLSAggregateProgramming.transcript P code pop Q N A a (table P pop a b c H) (popTable P a b J)).map
        (fun t => decide (favorable Q c t))) true) ≤
    run P code pop Q N T A (key P a) (point P a.val) (point P b.val) c H J (P.val.g1 (a.val*b.val%P.val.q)) := by
  let H' := table P pop a b c H
  let J' := popTable P a b J
  let pk := publicKey P pop J' a
  simp only [BLSAggregateProgramming.transcript,Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure,PMF.map_bind,PMF.pure_map,run,installed,PMF.bind_apply]
  apply tsum_le_tsum
  rintro ⟨w,s⟩
  change _ * (PMF.pure (decide (favorable Q c (BLSAggregateROM.finish P code pop N H' J' pk w s))) true) ≤ _
  by_cases win : favorable Q c (BLSAggregateROM.finish P code pop N H' J' pk w s)
  · cases hf : BLSAggregateROM.finish P code pop N H' J' pk w s with
    | none => rw [hf] at win; exact False.elim win
    | some x =>
      obtain ⟨j,S⟩ := x
      have embedded := win
      rw [hf] at embedded
      obtain ⟨⟨fresh,_⟩,good⟩ := embedded
      have markj : c j=true := by simpa [BLSMarking.allowable] using good j
      obtain ⟨same,sol⟩ := BLSAggregateOutput.found P code pop T N hn a b c H J w s j S hf markj
      have safe : ¬BLSSimulation.contaminated c s := by
        rintro ⟨i,hi,hc⟩
        have hin : i∈S := same ▸ List.mem_toFinset.mpr hi
        have ne : i≠j := fun he => fresh (he ▸ hin)
        simpa [BLSMarking.allowable,ne,hin,hc] using good i
      change _ ≤ A.runWith _ _ [] (w,s) * BLSAggregateOutput.extract P code pop T N (key P a).val c H J w _
      rw [clean P code pop Q a b c H J A _ w s safe,sol,installed P pop a b J]
      simp [show favorable Q c (some (j,S)) from hf ▸ win]
  · simp [win]

noncomputable def solver (pop : Bool) (Q N : ℕ) (T : Transfer P) (A : Machine (if pop then 3 else 2))
    (pk : Key P) (u v : BasePoint) :=
  (markLaw (I:=I) Q).bind fun c =>
    (maskLaw (I:=Option (Key P) × I) P).bind fun H =>
      (maskLaw (I:=Key P) P).bind fun J => run P code pop Q N T A pk u v c H J

noncomputable def onInput (pop : Bool) (Q N : ℕ) (T : Transfer P) (A : Machine (if pop then 3 else 2))
    (w : Word) : PMF Word :=
  let n := 2*P.val.curve.width+1
  let k := 4*P.val.curve.width+1
  match readKey P ((w.drop n).take k) with
  | none => PMF.pure []
  | some pk => solver P code pop Q N T A pk (BLSExtraction.readPoint P (w.take n)) (BLSExtraction.readPoint P (w.drop (n+k)))

theorem instance_law (pop : Bool) (Q N : ℕ) (T : Transfer P) (A : Machine (if pop then 3 else 2))
    (a b : Scalar P) :
    onInput P code pop Q N T A (P.val.g1 a.val ++ P.val.g2 a.val ++ P.val.g1 b.val) =
      solver P code pop Q N T A (key P a) (point P a.val) (point P b.val) := by
  have n : (P.val.g1 a.val).length=2*P.val.curve.width+1 := CurvePoint.point_len _ _
  have k := BLSReference.g2_len P a.val
  have both := List.length_append (as:=P.val.g1 a.val) (bs:=P.val.g2 a.val)
  have read (v : ℕ) : BLSExtraction.readPoint P (P.val.g1 v) = point P v :=
    BLSExtraction.read_encoded P _ (point_reduced P _)
  have keyOk : readKey P (P.val.g2 a.val) = some (key P a) := by
    simp [readKey,show P.val.g2 a.val ∈ keys P from (key P a).property,key]
  unfold onInput
  dsimp only
  rw [←n,←k,←both,List.drop_append_length,List.append_assoc,List.drop_append_length,
    List.take_append_length,List.take_append_length,keyOk,read,read]

open Classical in
noncomputable def success (pop : Bool) (Q N : ℕ) (T : Transfer P) (A : Machine (if pop then 3 else 2)) :=
  (coCDHLaw P.val).bind fun (w,S) =>
    (onInput P code pop Q N T A w).map fun s => decide (s∈S)

private theorem bind_le {U V X : Type} (D : PMF U) (f : U → PMF V) (g : U → PMF X)
    (v : V) (x : X) (h : ∀ u, f u v ≤ g u x) : D.bind f v ≤ D.bind g x := by
  simp only [PMF.bind_apply]
  exact tsum_le_tsum fun u => mul_le_mul_right (h u) _

open Classical in
theorem bound (pop : Bool) (Q N : ℕ) (T : Transfer P) (hn : N<P.val.q)
    (A : Machine (if pop then 3 else 2)) :
    prob (experiment P code pop Q N A) (BLSMarking.eligible Q) ≤
      2.72*((Q:ℝ)+1)*((success P code pop Q N T A) true).toReal := by
  apply (marked_aggregate P code pop Q N A).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold prob
  rw [show {b : Bool | b=true} = {true} from rfl,PMF.toOuterMeasure_apply_singleton]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  let exp := experiment P code pop Q N A
  let F := fun c : I → Bool => exp.map fun t => decide (favorable Q c t)
  have defer' : exp.bind (BLSMarking.post Q) = (markLaw (I:=I) Q).bind F := by
    rw [show BLSMarking.post (I:=I) Q = (fun t => (markLaw Q).map (fun c => decide (favorable Q c t))) from funext (BLSReference.defer Q)]
    unfold F
    simp only [BLSReference.defer,PMF.map,Function.comp_def]
    exact PMF.bind_comm _ _ _
  change exp.bind _ true ≤ _
  rw [defer']
  unfold success coCDHLaw
  simp only [BLSReference.scalar_law,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
    PMF.bind_bind,PMF.pure_bind,PMF.bind_map,Function.comp_def,instance_law,Set.mem_singleton_iff,
    Probability.PMF.map_decide_eq_apply_true]
  let observe := fun (a : Scalar P) (c : I → Bool) (H : Hash (I:=I) P) (J : PopHash P) =>
    (BLSAggregateProgramming.transcript P code pop Q N A a H J).map (fun t => decide (favorable Q c t))
  let atKey := fun (a : Scalar P) (c : I → Bool) =>
    (maskLaw (I:=Option (Key P) × I) P).bind (fun H => (maskLaw (I:=Key P) P).bind (observe a c H))
  have splitKey (c : I → Bool) : F c = (uniformScalar P).bind (fun a => atKey a c) := by
    change PMF.map _ ((uniformScalar P).bind (fun a => (maskLaw P).bind
      (fun H => (maskLaw P).bind (BLSAggregateProgramming.transcript P code pop Q N A a H)))) = _
    simp only [PMF.map_bind,atKey,observe]
  have hmap := congrArg (fun f => (markLaw (I:=I) Q).bind f true) (funext splitKey)
  rw [hmap]
  rw [PMF.bind_comm (markLaw (I:=I) Q) (uniformScalar P)]
  apply bind_le
  intro a
  let baseline := (markLaw (I:=I) Q).bind (atKey a)
  change baseline true ≤ _
  rw [show baseline = (uniformScalar P).bind (fun _ => baseline) by simp]
  apply bind_le
  intro b
  rw [Probability.PMF.map_decide_eq_apply_true]
  change (markLaw (I:=I) Q).bind (atKey a) true ≤
    solver P code pop Q N T A (key P a) (point P a.val) (point P b.val) (P.val.g1 (a.val*b.val%P.val.q))
  apply bind_le
  intro c
  have eq := (BLSAggregateProgramming.observer P pop a b c (observe a c)).symm
  change atKey a c = _ at eq
  rw [eq]
  apply bind_le
  intro H
  apply bind_le
  intro J
  exact fixed P code pop Q N T hn A a b c H J

end Foundations.BLSAggregateBound
