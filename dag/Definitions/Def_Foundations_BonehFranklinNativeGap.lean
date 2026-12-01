import Definitions.Def_Foundations_BonehFranklinNoChallenge

/-! Signed advantage identity for the native privacy game. Both hybrid
transitions measured by the stopped simulator carry the guessing factor.
The last term is the unconditioned native cipher-oracle program. -/
namespace Foundations.BonehFranklin.NativeGap
open SigabaNeo Cslib NoChallenge IndexedSimulator
open ROM (Word)
open scoped ENNReal

def target (z : Word × IBE.GameState) := z.1=[true] ∧ paired z.2
def hit {P : CP} (z : Word × IndexedSimulator.State P) := z.2.stopped=false ∧ target (z.1,z.2.native)
noncomputable def dh (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (b f : Bool) :=
  prob (TicketExperiment.game P p C b A f) hit
noncomputable def key (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (H : ℕ) (b f : Bool) :=
  prob (TicketExperiment.keyGame P p C b A H C.cipherParams.keyLen f) hit
noncomputable def cipher (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (b : Bool) :=
  outputsOne (CipherClient.world P p C b A)

private theorem splitProb {α : Type} (D : PMF α) (T E : α → Prop) :
    prob D E = prob D (fun x => E x ∧ T x)+prob D (fun x => E x ∧ ¬T x) := by
  classical
  have eq : D.toOuterMeasure {x | E x}=D.toOuterMeasure {x | E x ∧ T x}+D.toOuterMeasure {x | E x ∧ ¬T x} := by
    simp only [PMF.toOuterMeasure_apply,←ENNReal.tsum_add]
    exact tsum_congr fun x => by by_cases e : E x <;> by_cases t : T x <;> simp [Set.indicator,e,t]
  unfold prob
  rw [eq,ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (Probability.PMF.toOuterMeasure_le_one _ _))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Probability.PMF.toOuterMeasure_le_one _ _))]

private theorem preserved (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (b : Bool) (k : ℕ) :
    prob (privacyExp P.val p C b A) (fun z => z.1=[true] ∧ ¬paired z.2.1) =
    prob (UniformEndpoint.native P p C b A k) (fun z => z.1=[true] ∧ ¬paired z.2.1) := by
  classical
  unfold prob;congr 1
  simp only [PMF.toOuterMeasure_apply]
  apply tsum_congr;intro z
  by_cases live : z.1=[true] ∧ ¬paired z.2.1
  · rw [Set.indicator_of_mem (s:={z : Trace | z.1=[true] ∧ ¬paired z.2.1}) live,Set.indicator_of_mem (s:={z : Trace | z.1=[true] ∧ ¬paired z.2.1}) live]
    rw [UniformEndpoint.native,PMF.bind_apply]
    simp_rw [←NoChallenge.native P.val p C (UniformEndpoint.fixed C _) b b A z live.2]
    rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
  · simp [Set.indicator,live]

private theorem legal (b : Bool) (z : Word × IBE.GameState) (h : target z) :
    ∃ i, z.2.targets[if b then 1 else 0]?=some i := by
  obtain ⟨i,j,hij⟩ := h.2
  cases b <;> simp [hij]

theorem bit (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (H : ℕ) (b : Bool)
    (params : C.kdfParams=KDFHybrid.params P H C.cipherParams.keyLen)
    (messages : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    outputsOne (privacyExp P.val p C b A) =
      (A.time+1 : ℕ)*((dh P p C A b false-dh P p C A b true)+(key P p C A H b false-key P p C A H b true))+
      cipher P p C A b := by
  let D := privacyExp P.val p C b A
  let U := UniformEndpoint.native P p C b A C.cipherParams.keyLen
  have real := TicketExperiment.event P p C b A (fun t => target (t.1,t.2.1)) (fun t ht => legal b _ ht)
  have fake := UniformEndpoint.event P p C b A H C.cipherParams.keyLen (fun t => target (t.1,t.2.1)) (fun t ht => legal b _ ht)
  have e₁ : dh P p C A b false=prob D (fun t => target (t.1,t.2.1))/(A.time+1 : ℕ) := real
  have e₂ : key P p C A H b true=prob U (fun t => target (t.1,t.2.1))/(A.time+1 : ℕ) := fake
  have mid : dh P p C A b true=key P p C A H b false := congrArg (fun X => prob X hit) (TicketExperiment.ideal P p C b A H _ params)
  have ep : cipher P p C A b=outputsOne U := by
    unfold cipher outputsOne prob;rw [←CipherClient.native P p C b A messages,PMF.toOuterMeasure_map_apply];rfl
  have n : ((A.time+1:ℕ):ℝ)≠0 := by positivity
  have sd := splitProb D (fun z => paired z.2.1) (fun z => z.1=[true])
  have su := splitProb U (fun z => paired z.2.1) (fun z => z.1=[true])
  have off := preserved P p C A b C.cipherParams.keyLen
  change outputsOne D=_
  rw [ep,outputsOne,outputsOne,sd,su,e₁,mid,e₂]
  change _ + prob D _ = _ + (_ + prob U _)
  dsimp only [target]
  rw [show prob D (fun z => z.1=[true] ∧ ¬paired z.2.1)=prob U (fun z => z.1=[true] ∧ ¬paired z.2.1) from off]
  field_simp
  ring
end Foundations.BonehFranklin.NativeGap
