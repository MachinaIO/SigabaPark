import Definitions.Def_Foundations_ThresholdBLSAccountable
import Definitions.Def_Foundations_ThresholdBLSOracle
import CslibFrontier.Probability.PMF.Bind

/-! Adaptive anti-framing reduction. The final hash request preserves the signing ledger. -/
namespace Foundations.ThresholdBLSFraming
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSAccountable
variable (P : Certified.Params) {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
variable (code : M ↪ W)
abbrev Output (I M : Type) := M × Finset I × W

def roster (v : I) (pk : W) (others : I → F P) (i : I) :=
  if i=v then pk else P.val.g2 (others i).val

def leak (v : I) (others : I → F P) (i : I) := if i=v then 0 else others i

noncomputable def reduce (v : I) (A : (I → W) → (I → F P) → ProbOracleComp Spec (Output I M)) (others : I → F P)
    (pk : W) : ProbOracleComp Spec W := do
  let (m,J,s) ← A (roster P v pk others) (leak P v others)
  let h ← ask (1,code m)
  return encodeTuple [code m,recover P J v others h s]

def won (v : I) (t : ℕ) (a : I → F P) (H : M → F P) (o : Output I M × List M) : Prop :=
  o.1.1∉o.2 ∧ v∈o.1.2.1 ∧ accepts P (fun j => BLSAggregateROM.key P (scalar P (a j))) (H o.1.1) t o.1.2.1 o.1.2.2

private theorem decode (m : M) : decodeBy code (code m)=some m := by
  classical
  unfold decodeBy
  split
  next h => exact congrArg some (code.injective (Classical.choose_spec h))
  next h => exact (h ⟨m,rfl⟩).elim

theorem fresh (v : I) (t : ℕ) (a other : I → F P) (H : M → F P) (Q : ℕ)
    (A : (I → W) → (I → F P) → ProbOracleComp Spec (Output I M))
    (known : ∀ j,j≠v → other j=a j) :
    let O := BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H)
    let pk := P.val.g2 (a v).val
    let run := ProbOracleComp.runWith O (A (fun i => P.val.g2 (a i).val) (leak P v a)) []
    let ordinary := ProbOracleComp.runWith O (reduce P code v A other pk) []
    prob run (won P v t a H) ≤ prob ordinary (fun r => ∃ m,
      BLSForgery.finish P code (scalar P (a v)) (scalar P ∘ H) r.1 r.2=some (m,r.2.toFinset) ∧ m∉r.2) := by
  classical
  intro O pk run ordinary
  have keys : roster P v pk other=(fun i => P.val.g2 (a i).val) := by
    funext i;by_cases e : i=v <;> simp [roster,e,pk,known]
  have secrets : leak P v other=leak P v a := by
    funext i;by_cases e : i=v <;> simp [leak,e,known]
  let f := fun o : Output I M × List M =>
    (encodeTuple [code o.1.1,recover P o.1.2.1 v other (encode P (H o.1.1)) o.1.2.2],o.2)
  have eqn : ordinary=run.map f := by
    unfold ordinary reduce run
    rw [ProbOracleComp.runWith_bind,keys,secrets,←PMF.bind_pure_comp]
    congr 1
    funext o
    obtain ⟨⟨m,J,s⟩,log⟩ := o
    simp [O,ask,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,
      BLSForgery.handler,decode,Function.comp_def,encode,ThresholdBLSLinear.scalar,PMF.pure_bind,f]
  rw [eqn]
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
  apply run.toOuterMeasure.mono
  rintro ⟨⟨m,J,s⟩,log⟩ ⟨fresh,hit,good⟩
  refine ⟨m,?_,fresh⟩
  have sig := extract P a other v (H m) t J s good hit known
  have parsed : decodeArgs 2 (encodeTuple [code m,recover P J v other (encode P (H m)) s])=some [code m,recover P J v other (encode P (H m)) s] := CPACipher.decodeArgs_encodeTuple [code m,recover P J v other (encode P (H m)) s]
  have valid := (valid_iff P (a v) (H m) _).2 sig
  simp only [f,BLSForgery.finish,parsed,decode,Function.comp_def]
  exact if_pos valid

end Foundations.ThresholdBLSFraming
