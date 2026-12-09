import Definitions.Def_Foundations_BonehBoyenExceptionalForgery
import Definitions.Def_Foundations_BonehBoyenForgeryCost

/-! A q-SDH solver consuming the second orientation's unscaled forgery point.
The nonce is an ordinary input word. Normalization uses a scalar multiplication
on that point, so its discrete logarithm is never requested by the machine. -/
namespace Foundations.BonehBoyen.SecondSearch
open SigabaNeo Cslib Pairing PuncturedPoints RSAHashStages RSAHashWires ShamirRoot
open CertifiedOutput (gt twistPt)
open scoped ENNReal

def sizes (P : CP) := (P.val.q.log2+1)::StrongDHAnswer.sizes P
def packet (P : CP) (r c v w u : F P) := PuncturedTape.word P r :: StrongDHAnswer.input P c v w u
noncomputable def normal (P : CP) := ShamirRoot.seq
  (PuncturedTape.call P (sizes P) (.reg 0) (.reg 3) (PuncturedTape.zero P))
  (route (CurvePoint.size P.val.curve::sizes P) (tuple [.reg 2,.reg 3,.reg 0,.reg 5]))

theorem run (P : CP) (r c v w u : F P) :
    (normal P).M.run (encodeTuple (packet P r c v w u)) =
      PMF.pure (encodeTuple (StrongDHAnswer.input P c v (r*w) u)) := by
  let ws := packet P r c v w u
  have len (t : F P) : (P.val.g1 t.val).length=CurvePoint.size P.val.curve := CurvePoint.point_len ..
  have hl : ws.map List.length=sizes P := by
    simp [ws,packet,sizes,StrongDHAnswer.sizes,StrongDHAnswer.input,ForgeryOutput.sizes,
      PuncturedTape.word,DLog.GroupDesc.encScalar,DLog.ECParams.desc,DLog.bitsLE,Params.q]
    exact ⟨len w,len u⟩
  have mul := (clock P r w 0).2
  simp only [zero_add] at mul
  have first : (PuncturedTape.call P (sizes P) (.reg 0) (.reg 3) (PuncturedTape.zero P)).M.run (encodeTuple ws)=
      PMF.pure (encodeTuple (P.val.g1 (r*w).val::ws)) := by
    apply save_run _ _ _ _ _ hl
    simpa only [ws,packet,StrongDHAnswer.input,eval_tuple,eval,List.map_cons,List.map_nil,
      PuncturedTape.word,PuncturedTape.zero,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,List.map_id] using mul
  rw [normal,followed _ _ _ _ first,route_run _ _ _ (by simp [len,hl])]
  simp [ws,packet,StrongDHAnswer.input,eval_tuple,eval]

def good (P : CP) (n : ℕ) (us : List (F P)) : Set Word := {z |
  ∃ a b m r w blind : F P, b.val=n ∧ r≠0 ∧ blind≠0 ∧
    (m+a)/r∉us ∧ BB.verify P.val ⟨twistPt P a,twistPt P b,gt P (blind*ExceptionalSchedule.value us b)⟩
      m.val (r.val,pt P w)=true ∧
    z=encodeTuple (packet P r ((m+a)/r) (blind*evalPoly (-((m+a)/r)) (ExceptionalSchedule.coefficients us))⁻¹
      w (blind*quotientEval b (-((m+a)/r)) (ExceptionalSchedule.coefficients us)))}

theorem accepted (P : CP) (n : ℕ) (us : List (F P)) (z : Word) (hz : z∈good P n us) :
    ((normal P).M.run z).support⊆ForgeryCost.good P n us := by
  obtain ⟨a,b,m,r,w,t,hb,hr,ht,ext,hv,rfl⟩ := hz
  rw [run,PMF.support_pure]
  apply Set.singleton_subset_iff.mpr
  refine ⟨b,(m+a)/r,r*w,t,hb,ht,ext,?_,rfl⟩
  have eq := CertifiedVerifier.bb P _ _ _ _ _ _ hv
  calc
    _ = w*(a+m+b*r) := by field_simp;ring
    _ = _ := eq

noncomputable def game (P : CP) (d : ℕ) (us : List (F P)) :=
  (scalar P.val).map fun n => (encodeTuple (SearchWrapper.fields P.val d n 0 true),good P n us)
noncomputable def solver (P : CP) (d : ℕ) (A : Machine) := ForgeryCost.solve P d (A.andThenLin (normal P).M)
noncomputable def factor (P : CP) (d : ℕ) := ForgeryCost.factor P d * (500000*(normal P).bound)

theorem process {ι : Type} (D : PMF ι) (x : ι → Word) (src tgt : ι → Set Word)
    (A B : Machine) (keep : ∀ n w, w∈src n → (B.run w).support ⊆ tgt n) :
    A.solveProb (D.map (fun n => (x n,src n))) ≤
      (A.andThenLin B).solveProb (D.map (fun n => (x n,tgt n))) := by
  classical
  rw [NumberKit.solveProb_eq,NumberKit.solveProb_eq,NumberKit.tsum_map_mul,NumberKit.tsum_map_mul]
  apply ENNReal.toReal_mono
  · apply ne_of_lt
    calc
      _ ≤ ∑' n, D n * 1 := ENNReal.tsum_le_tsum fun n =>
        mul_le_mul_right (Probability.PMF.toOuterMeasure_le_one _ _) _
      _ < ⊤ := by simp
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  rw [Machine.run_andThenLin,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases ok : w∈src n
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (keep n w ok),mul_one]
    exact Set.indicator_le_self _ _ _
  · simp [Set.indicator_of_notMem ok]

attribute [local irreducible] normal
theorem gain (P : CP) (hq : 3<P.val.q) (d : ℕ) (ds : List ℕ) (us : List (F P)) (A : Machine) :
    A.solveProb (game P d us) ≤ (qSDH.problem ⟨P.val,d,ds⟩).gain (solver P d A) :=
  (process (scalar P.val) (fun n => encodeTuple (SearchWrapper.fields P.val d n 0 true))
    (fun n => good P n us) (fun n => ForgeryCost.good P n us) A (normal P).M
    (fun n w => accepted P n us w)).trans (ForgeryCost.gain P hq d ds us (A.andThenLin (normal P).M))

theorem cost (P : CP) (d : ℕ) (A : Machine) :
    (solver P d A).cost≤factor P d*A.cost := by
  obtain ⟨c,rfl,h⟩ := ForgeryCost.uniform
  have a := h P d (A.andThenLin (normal P).M)
  have e := (Machine.cost_andThenLin_le_mul A (normal P).M).trans (Nat.mul_le_mul_left _ (normal P).cost)
  have t := a.trans (Nat.mul_le_mul_left _ e)
  exact t.trans_eq (by unfold factor ForgeryCost.factor; ring)

theorem bits (P : CP) (hq : 3<P.val.q) (d H s : ℕ) (ds : List ℕ) (us : List (F P))
    (hard : qSDH.HardAt ⟨P.val,d,ds⟩ H) (budget : 2^s*factor P d≤2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (game P d us)) := by
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simpa using gain P hq d ds us A) (cost P d A) (hard (solver P d A))
  simp only [one_mul,mul_zero,add_zero]
  exact_mod_cast budget
end Foundations.BonehBoyen.SecondSearch
