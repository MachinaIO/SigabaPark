import Definitions.Def_Foundations_BLSReference

/-!
# BLS co-CDH reference success bound

The numerical loss in Boneh–Shoup (15.9) holds for the exact reference
solver on a challenger-drawn instance. The finite eager tables here are
probability spaces. A uniform oracle-free tape implementation requires
on-demand sampling and explicit state handling.
-/
namespace Foundations.BLSReference
open SigabaNeo Cslib Pairing BLSGroupROM BLSArithmetic BLSExtraction BLSSimulation ROM

variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : Certified.Params) (code : I ↪ Word)

noncomputable def markLaw (Q : ℕ) := Probability.PMF.pi (fun _ : I => BLSMarking.coin Q)
noncomputable def maskLaw := Probability.PMF.pi (fun _ : I => uniformScalar P)

private theorem decisions {p r : Prop} (d : Decidable p) (e : Decidable r) (h : p ↔ r) :
    @decide p d = @decide r e := by
  cases d <;> cases e <;> simp_all

open Classical in
theorem defer (Q : ℕ) (t : BLSMarking.Transcript I) :
    BLSMarking.post Q t = (markLaw (I := I) Q).map (fun c => decide (favorable Q c t)) := by
  rcases t with _|⟨j,S⟩
  · have h (c : I → Bool) : decide (favorable Q c none) = false :=
      decide_eq_false (by simp [favorable])
    simp [h,BLSMarking.post,PMF.map,Function.comp_def]
  · simp only [BLSMarking.post,markLaw]
    apply congrArg (fun f => (Probability.PMF.pi (fun _ : I => BLSMarking.coin Q)).map f)
    funext c
    exact decisions _ _ Iff.rfl

private theorem commuteDraw {T U C R : Type} (D : PMF T) (A : T → PMF U) (coins : PMF C)
    (f : T → U → C → R) :
    (D.bind fun t => (A t).bind fun u => coins.map (f t u)) =
      (coins.bind fun c => D.bind fun t => (A t).map fun u => f t u c) := by
  simp only [PMF.map,Function.comp_def]
  have inner (t : T) := PMF.bind_comm (A t) coins (fun u c => PMF.pure (f t u c))
  simp_rw [inner]
  exact PMF.bind_comm _ _ _

noncomputable def markedRun (Q : ℕ) (A : Machine 2) (a : Scalar P)
    (c : I → Bool) (H : I → Scalar P) :=
  (A.runWith (BLSForgery.handler P code Q a H) (P.val.g2 a.val) []).map (wins P code Q a H c)

theorem deferred_machine (Q : ℕ) (A : Machine 2) :
    (BLSForgery.experiment P code Q A).bind (BLSMarking.post Q) =
    (uniformScalar P).bind fun a => (markLaw (I := I) Q).bind fun c =>
      (maskLaw (I := I) P).bind (markedRun P code Q A a c) := by
  classical
  simp only [BLSForgery.experiment,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,PMF.pure_bind]
  congr 1
  funext a
  simp_rw [defer]
  exact commuteDraw _ _ _ _

private theorem bind_le {T U V : Type} (D : PMF T) (F : T → PMF U) (G : T → PMF V)
    (u : U) (v : V) (h : ∀ t, F t u ≤ G t v) : D.bind F u ≤ D.bind G v := by
  simp only [PMF.bind_apply]
  exact tsum_le_tsum fun t => mul_le_mul_right (h t) _

theorem conditional_bound (Q : ℕ) (A : Machine 2) (a b : Scalar P) :
    ((markLaw (I := I) Q).bind fun c => (maskLaw P).bind (markedRun P code Q A a c)) true ≤
      solver P code Q A (point P a.val) (point P b.val) (P.val.g2 a.val)
        (P.val.g1 (a.val*b.val%P.val.q)) := by
  unfold solver
  apply bind_le
  intro c
  have shift := table_shift (I := I) P b c
  have restore := congrArg (fun law : PMF (I → Scalar P) =>
    law.bind (markedRun P code Q A a c)) shift.symm
  change (maskLaw P).bind (markedRun P code Q A a c) true ≤ _
  change (maskLaw P).bind _ = _ at restore
  rw [restore,PMF.bind_map]
  apply bind_le
  intro mask
  exact fixed_tables P code Q A a b c mask

private theorem as_test {T : Type} [BEq T] [LawfulBEq T] (D : PMF T) (t : T) :
    (D.map (fun a => a == t)) true = D t := by
  classical
  rw [PMF.map_apply,tsum_eq_single t]
  · simp
  · intro z hz
    simp [beq_eq_false_iff_ne.mpr hz]

noncomputable def referenceSuccess (Q : ℕ) (A : Machine 2) : PMF Bool := do
  let a ← uniformScalar P
  let b ← uniformScalar P
  (solver P code Q A (point P a.val) (point P b.val) (P.val.g2 a.val)).map
    (fun w => w == P.val.g1 (a.val*b.val%P.val.q))

theorem security_reference (Q : ℕ) (A : Machine 2) :
    prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
      2.72*((Q:ℝ)+1) * ((referenceSuccess P code Q A) true).toReal := by
  have lower := BLSForgery.marked_forgery P code Q A
  apply lower.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold prob
  rw [show {b : Bool | b = true} = {true} from rfl,PMF.toOuterMeasure_apply_singleton,
    deferred_machine]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  apply bind_le
  intro a
  let baseline := (markLaw (I := I) Q).bind fun c => (maskLaw P).bind (markedRun P code Q A a c)
  change baseline true ≤ _
  rw [show baseline = (uniformScalar P).bind (fun _ => baseline) by simp]
  apply bind_le
  intro b
  rw [as_test]
  exact conditional_bound P code Q A a b

theorem g2_len (a : ℕ) : (P.val.g2 a).length = 4*P.val.curve.width+1 := by
  unfold Pairing.Params.g2
  cases P.val.smul2 a P.val.gen2 <;>
    simp [Pairing.Params.encTwist,Pairing.Params.enc2,DLog.bitsLE] <;> omega

theorem on_challenge (Q : ℕ) (A : Machine 2) (a b : ℕ) :
    onInstance P code Q A (P.val.g1 a ++ P.val.g2 a ++ P.val.g1 b) =
      solver P code Q A (point P a) (point P b) (P.val.g2 a) := by
  have h₁ : (P.val.g1 a).length = 2*P.val.curve.width+1 :=
    CurvePoint.point_len P.val.curve _
  have h₂ := g2_len P a
  have ra (x : ℕ) : readPoint P (P.val.g1 x) = point P x :=
    read_encoded P _ (point_reduced P x)
  have whole := List.length_append (as := P.val.g1 a) (bs := P.val.g2 a)
  unfold onInstance
  dsimp only
  rw [←h₁,←h₂,←whole,List.drop_append_length,ra,List.append_assoc,List.take_append_length,
    List.drop_append_length,List.take_append_length,ra]

theorem scalar_law : Pairing.scalar P.val = (uniformScalar P).map Fin.val := by
  have hp := (Pairing.Params.primes_of_check P.property.1).2
  let e : P.val.curve.desc.Exp ≃ Scalar P := finCongr (Nat.sub_add_cancel hp.one_le)
  have he := Probability.PMF.uniformOfFintype_map_equiv e
  change _ = (Probability.PMF.uniformOfFintype (Scalar P)).map Fin.val
  rw [←he,PMF.map_comp]
  rfl

open Classical in
noncomputable def challengerSuccess (Q : ℕ) (A : Machine 2) : PMF Bool :=
  (Pairing.coCDHLaw P.val).bind fun (w,S) =>
    (onInstance P code Q A w).map fun v => decide (v ∈ S)

theorem actual_challenger (Q : ℕ) (A : Machine 2) :
    challengerSuccess P code Q A = referenceSuccess P code Q A := by
  classical
  unfold challengerSuccess Pairing.coCDHLaw referenceSuccess
  simp only [scalar_law,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
    PMF.bind_bind,PMF.pure_bind,PMF.bind_map,Function.comp_def,on_challenge,Set.mem_singleton_iff]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq,Set.mem_singleton_iff, Set.mem_setOf_eq]

theorem challenger_bound (Q : ℕ) (A : Machine 2) :
    prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
      2.72*((Q:ℝ)+1) * ((challengerSuccess P code Q A) true).toReal := by
  rw [actual_challenger]
  exact security_reference P code Q A

end Foundations.BLSReference
