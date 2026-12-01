import Definitions.Def_Foundations_BLSAggregateDriver
import Definitions.Def_Foundations_BLSAggregatePostLaw
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
theorem isolated {ops : ℕ} {S : Type} (r : BLSClosedDriver.Stages ops) (A : Machine ops) (s : S)
    (E : S → Word) (ok : S → Prop) (O : Fin (ops+1) × Word → StateT S PMF Word)
    (init : ok s) (cap : ∀ s,ok s → (E s).length≤r.stateLen)
    (law : ∀ o q s,q.length≤(QFetchU.machine [] r.readLen A).time → ok s →
      (r.ports o).run (encodeTuple [q,E s])=(O (o,q) s).map (fun z => encodeTuple [z.1,E z.2]))
    (stable : ∀ o q s,q.length≤(QFetchU.machine [] r.readLen A).time → ok s →
      ∀ z∈(O (o,q) s).support,ok z.2 ∧ z.1.length≤r.replyLen)
    (readable : ∀ z∈(O (Fin.last ops,[]) s).support,z.1.length≤r.readLen) :
    let core := BLSClosedDriver.core r A
    (core.andThenLin ((LamportPostU.unpack core.time).andThenLin r.finish)).run (E s)=
      (O (Fin.last ops,[]) s).bind (fun start => (A.runWith (fun q => O (q.1.castSucc,q.2)) start.1 start.2).bind
        (fun z => r.finish.run (encodeTuple [z.1,E z.2]))) := by
  let r' := {r with setup := GGMHM.idM r.stateLen}
  have setup : r'.setup.run (E s)=(PMF.pure s).map E := (GGMHM.run_idM _ _ (cap _ init)).trans (PMF.pure_map ..).symm
  have h := BLSClosedDriver.law r' A (E s) (PMF.pure s) E ok O setup (by simpa using init) cap law stable (by simpa using readable)
  simp only [BLSClosedDriver.machine,Machine.run_andThenLin,setup,PMF.pure_map,PMF.pure_bind] at h
  dsimp only
  rw [Machine.run_andThenLin]
  exact h
open Classical in
noncomputable def accepted (D : PMF Word) (target : Set Word) := (D.map fun v => decide (v∈target)) true
theorem bind_le {α : Type} (d : PMF α) (f g : α → PMF Word) (S : Set Word)
    (h : ∀ z∈d.support,accepted (f z) S≤accepted (g z) S) :
    accepted (d.bind f) S≤accepted (d.bind g) S := by
  simp only [accepted,PMF.map_bind,PMF.bind_apply]
  apply tsum_le_tsum
  intro i
  by_cases hi : i∈d.support
  · exact mul_le_mul_right (h i hi) _
  · simp [(PMF.apply_eq_zero_iff d i).mpr hi]

theorem lawful_eq {α : Type} [DecidableEq α] (a b : BEq α) [ha : @LawfulBEq α a] [hb : @LawfulBEq α b] : a=b := by
  apply congrArg BEq.mk
  funext x y
  exact (@Bool.beq_eq_decide_eq α a ha _ x y).trans (@Bool.beq_eq_decide_eq α b hb _ x y).symm

theorem publicStep (pop : Bool) (Q t : ℕ) (pk : Key P) (a b : Scalar P) :
    BLSSharedHost.step P (BLSBoundedReduction.entries P Q t)
      (BLSAggregateClient.handler P code pop Q pk (point P a.val) (point P b.val)) =
      BLSAggregatePublic.oracle P code pop Q t pk a b := by
  let eval (e : BEq (Idx P I)) := @BLSSharedHost.step I P (Idx P I) e (ops pop)
    (BLSBoundedReduction.entries P Q t) (BLSAggregateClient.handler P code pop Q pk (point P a.val) (point P b.val))
  exact congrArg eval (lawful_eq (inferInstance : BEq (Idx P I)) instBEqOfDecidableEq)

theorem terminalLaw (pop : Bool) (Q t M : ℕ) (pk : Key P) (w : Word) (tab : BLSAggregateSample.Dict (I:=I) P) :
    (ProbOracleComp.runWith (memoize (fun _ : Idx P I => BLSBoundedReduction.entries P Q t)) (last P code pop M pk w) tab).bind
      (fun r => output P pop T r.1) = BLSAggregateAdaptiveFold.finish P (BLSBoundedReduction.entries P Q t) pop pk T code M w tab := by
  let eval (e : BEq (Idx P I)) := (ProbOracleComp.runWith (@memoize (Idx P I) (Entry P) PMF _ e
    (fun _ => BLSBoundedReduction.entries P Q t)) (last P code pop M pk w) tab).bind (fun r => output P pop T r.1)
  exact (congrArg eval (lawful_eq (inferInstance : BEq (Idx P I)) instBEqOfDecidableEq)).trans
    (BLSAggregateAdaptiveFold.finish_law P (BLSBoundedReduction.entries P Q t) pop pk T code M w tab).symm

theorem rawInput (pop : Bool) (Q t M : ℕ) (A : Machine (ops pop)) (a b : Scalar P) :
    BLSAggregateBounded.onInput P code pop Q M t T A (P.val.g1 a.val++P.val.g2 a.val++P.val.g1 b.val) =
    BLSAggregateOnline.solve P code (BLSBoundedReduction.entries P Q t) pop Q M (key P a)
      (point P a.val) (point P b.val) A T := by
  have h₁ : (P.val.g1 a.val).length=2*P.val.curve.width+1 := CurvePoint.point_len .. 
  have h₂ := BLSReference.g2_len P a.val
  have ra (x : ℕ) : BLSExtraction.readPoint P (P.val.g1 x)=point P x := BLSExtraction.read_encoded P _ (point_reduced P x)
  have whole := List.length_append (as:=P.val.g1 a.val) (bs:=P.val.g2 a.val)
  have hk : readKey P (P.val.g2 a.val)=some (key P a) := by simp [readKey,show P.val.g2 a.val∈keys P from (key P a).property,key]
  unfold BLSAggregateBounded.onInput
  dsimp only
  rw [←h₁,←h₂,←whole,List.drop_append_length,List.append_assoc,List.take_append_length,List.drop_append_length,List.take_append_length,hk,ra,ra]
end Foundations.BLSClosedAggregate
