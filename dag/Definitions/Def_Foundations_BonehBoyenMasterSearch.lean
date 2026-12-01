import Definitions.Def_Foundations_BonehBoyenMasterMachine
import Definitions.Def_Foundations_BonehBoyenForgeryCost

/-! A raw d-CDH reduction for the disclosed master-message branch. The reduction
saves the public twist while the arbitrary randomized client sees the full framed
challenge. Its output is consumed by the pairing tape on all paths. -/
namespace Foundations.BonehBoyen.MasterSearch
open SigabaNeo Cslib Pairing PuncturedPoints RSAHashStages RSAHashWires ShamirRoot
open scoped ENNReal

def ks (P : CP) (d : ℕ) := SearchWrapper.lengths P.val d false
def cap (P : CP) (d : ℕ) := bytes [bytes (ks P d),4*P.val.curve.width+1]
noncomputable def keep (P : CP) (d : ℕ) := route (ks P d) (tuple [.input,.reg (d+1)])
noncomputable def core (P : CP) (d : ℕ) (E : Evaluator P.val) (A : Machine) :=
  ShamirRoot.seq (keep P d) (ShamirRoot.seq (first (cap P d) ⟨A,A.cost,le_rfl⟩) (MasterMachine.stage P d E))
noncomputable def solver (P : CP) (d : ℕ) (E : Evaluator P.val) (A : Machine) :=
  SearchWrapper.wrapper (ks P d) (core P d E A).M

theorem run (P : CP) (d a h : ℕ) (E : Evaluator P.val) (A : Machine) :
    let input := encodeTuple (SearchWrapper.fields P.val d a h false)
    (core P d E A).M.run input = (A.run input).bind fun m =>
      (MasterMachine.stage P d E).M.run (encodeTuple [m,P.val.g2 h]) := by
  let xs := SearchWrapper.powersList P.val d a
  let ws := SearchWrapper.fields P.val d a h false
  let x := encodeTuple ws
  have lx : xs.length=d := by simp [xs,SearchWrapper.powersList]
  have idx : ws[d+1]?=some (P.val.g2 h) := by
    change (xs ++ [_,_,_])[d+1]?=_
    rw [List.getElem?_append_right (by omega),lx]
    simp
  have lens : ws.map List.length=ks P d := SearchWrapper.layout P.val d a h false
  have saved : (keep P d).M.run x=PMF.pure (encodeTuple [x,P.val.g2 h]) := by
    change (route (ks P d) (tuple [.input,.reg (d+1)])).M.run (encodeTuple ws)=_
    rw [route_run _ _ ws lens]
    simp [eval_tuple,eval,idx,x]
  have room : (encodeTuple [x,P.val.g2 h]).length≤cap P d := by
    simp only [cap,x,enc_len,List.map_cons,List.map_nil,lens,SearchWrapper.twistLen,Nat.le_refl]
  have carried := Carry.run_onFirst A (cap P d) x (encodeTuple [P.val.g2 h]) room
  have carry : (first (cap P d) ⟨A,A.cost,le_rfl⟩).M.run (encodeTuple [x,P.val.g2 h])=
      (A.run x).map (fun w => encodeTuple [w,P.val.g2 h]) := carried
  change (core P d E A).M.run x=_
  rw [core,followed _ _ _ _ saved,ShamirRoot.seq,Machine.run_andThenLin]
  rw [carry,PMF.bind_map]
  rfl

attribute [local irreducible] core keep MasterMachine.stage

def emitted (P : CP) (a h : ℕ) : Set Word := {w | ∃ m v : F P, m.val=a ∧ v.val=h ∧ w=CurveField.word P.val.q m.val}
noncomputable def game (P : CP) (d : ℕ) := (SearchWrapper.joint P.val).map fun z =>
  (encodeTuple (SearchWrapper.fields P.val d z.1 z.2 false),emitted P z.1 z.2)

private theorem monotone (D : PMF Word) (k : Word → PMF Word) (good tgt : Set Word)
    (ok : ∀ x∈good, (k x).support⊆tgt) :
    D.toOuterMeasure good ≤ (D.bind k).toOuterMeasure tgt := by
  classical
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum;intro x
  by_cases hx : x∈good
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (ok _ hx),mul_one]
    exact Set.indicator_le_self _ _ _
  · simp [Set.indicator_of_notMem hx]

private theorem lift {ι : Type} (D : PMF ι) (x : ι → Word) (src tgt : ι → Set Word)
    (A B : Machine) (K : ι → Word → PMF Word)
    (law : ∀ z, B.run (x z)=(A.run (x z)).bind (K z))
    (ok : ∀ z w, w∈src z → (K z w).support⊆tgt z) :
    A.solveProb (D.map fun z => (x z,src z)) ≤ B.solveProb (D.map fun z => (x z,tgt z)) := by
  rw [NumberKit.solveProb_eq,NumberKit.solveProb_eq,NumberKit.tsum_map_mul,NumberKit.tsum_map_mul]
  apply ENNReal.toReal_mono
  · apply ne_of_lt
    calc
      _ ≤ ∑' z, D z * 1 := ENNReal.tsum_le_tsum fun z =>
        mul_le_mul_right (Probability.PMF.toOuterMeasure_le_one _ _) _
      _ < ⊤ := by simp
  apply ENNReal.tsum_le_tsum;intro z
  apply mul_le_mul_right
  rw [law]
  exact monotone _ _ _ _ (ok z)

theorem gain (P : CP) (d : ℕ) (ds : List ℕ) (E : Evaluator P.val) (A : Machine) :
    A.solveProb (game P d) ≤ (dCDH.problem ⟨P.val,d,ds⟩).gain (solver P d E A) := by
  apply LE.le.trans_eq _ (SearchWrapper.dGain P.val d ds (core P d E A).M).symm
  apply lift (SearchWrapper.joint P.val) (fun z => encodeTuple (SearchWrapper.fields P.val d z.1 z.2 false))
    (fun z => emitted P z.1 z.2) (SearchWrapper.dOK P.val d) A (core P d E A).M
    (fun z w => (MasterMachine.stage P d E).M.run (encodeTuple [w,P.val.g2 z.2]))
    (fun z => run P d z.1 z.2 E A)
  intro z
  rintro _ ⟨m,h,hm,hh,rfl⟩
  rw [←hh,MasterMachine.run,PMF.support_pure]
  apply Set.singleton_subset_iff.mpr
  change P.val.gt (h*m^(d+1)).val=P.val.gt _
  rw [ZMod.val_mul,←hm,←hh,DLog.powMod_eq]
  have pw : (m^(d+1)).val=m.val^(d+1)%P.val.q := by
    rw [←ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val]
  rw [pw]

noncomputable def multiplier (P : CP) (d : ℕ) (pairBound : ℕ) :=
  SearchWrapper.factor (ks P d)*(500000*(keep P d).bound)*(500000*Carry.onFirstFactor (cap P d)*pairBound)

theorem cost (P : CP) (d : ℕ) (E : Evaluator P.val) (A : Machine) :
    (solver P d E A).cost ≤ multiplier P d (MasterMachine.stage P d E).bound*A.cost := by
  have le := (SearchWrapper.cost (ks P d) (core P d E A).M).trans
    (Nat.mul_le_mul_left _ (core P d E A).cost)
  apply le.trans_eq
  simp only [core,ShamirRoot.seq,first,multiplier]
  ring

theorem bits (P : CP) (d H s : ℕ) (ds : List ℕ) (E : Evaluator P.val)
    (hard : dCDH.HardAt ⟨P.val,d,ds⟩ H)
    (budget : 2^s*multiplier P d (MasterMachine.stage P d E).bound≤2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (game P d)) := by
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simpa using gain P d ds E A) (cost P d E A) (hard (solver P d E A))
  simp only [one_mul,mul_zero,add_zero]
  exact_mod_cast budget
end Foundations.BonehBoyen.MasterSearch
