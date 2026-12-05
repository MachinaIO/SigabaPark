import Definitions.Def_Foundations_ThresholdRSAIntervalTape

/-! The exact interval average from Exercise 22.9(c) and the bounded tape
experiment differ by at most twice the scalar sampling loss. This combines
with the secret-exponent shift error in the full-residue CPA game. -/
namespace Foundations.ThresholdRSAMaskGame
open SigabaNeo Cslib Probability Cslib.Probability.PMF ThresholdRSAIntervalTape
open SigabaNeo.Lattices.Algo
open scoped ENNReal
variable {n : ℕ} [NeZero n]

def residues (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun i := i.val
  invFun a := ⟨a.val,a.val_lt⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
  right_inv a := ZMod.natCast_zmod_val a

theorem avg (F : ℤ → PMF Bool) :
    (((uniformOfFintype (ZMod (n^2))).bind (fun z => F ((z.val:ℤ)+1))) true).toReal=
      ThresholdRSASplit.testShare n 0 (fun j => ((F j) true).toReal) := by
  rw [← uniformOfFintype_map_equiv (residues (n^2)),PMF.bind_map,toReal_uniformOfFintype_bind_apply,
    Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  have hv (i : Fin (n^2)) : ((residues (n^2)) i).val=i.val := by
    change ((i.val:ZMod (n^2))).val=i.val
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  simp only [Function.comp_apply,hv,ThresholdRSASplit.testShare,Nat.cast_pow,Nat.cast_zero,sub_zero]
  exact congrArg (· / (n:ℝ)^2) (Fin.sum_univ_eq_sum_range (fun j => ((F ((j:ℤ)+1)) true).toReal) (n^2))

theorem ideal (i : Fin 3) (finish : ℤ × ℤ → PMF Bool) :
    (((uniformOfFintype (Fin 2 → ZMod (n^2))).bind (fun z => finish (offsets z))) true).toReal =
      ThresholdRSAThree.observe n 0 i (fun uv => ((finish uv) true).toReal) := by
  let U := uniformOfFintype (ZMod (n^2))
  let e := (finTwoArrowEquiv (ZMod (n^2))).symm
  rw [← uniformOfFintype_map_equiv e,PMF.bind_map,← uniformOfFintype_prod,PMF.bind_bind]
  change ((U.bind (fun x => (U.map (Prod.mk x)).bind (fun xy =>
    finish ((xy.1.val:ℤ)+1,(xy.2.val:ℤ)+1)))) true).toReal=_
  simp only [PMF.bind_map,Function.comp_def]
  by_cases h : i=1
  · simp only [ThresholdRSAThree.observe,h,if_pos]
    rw [avg (n:=n) (fun x => U.bind (fun y => finish (x,(y.val:ℤ)+1)))]
    exact congrArg (ThresholdRSASplit.testShare n 0) (funext fun x => avg (n:=n) (fun y => finish (x,y)))
  · rw [PMF.bind_comm]
    simp only [ThresholdRSAThree.observe,if_neg h,ite_self]
    rw [avg (n:=n) (fun y => U.bind (fun x => finish ((x.val:ℤ)+1,y)))]
    exact congrArg (ThresholdRSASplit.testShare n 0) (funext fun y => avg (n:=n) (fun x => finish (x,y)))

variable {Msg Ct : Type}

noncomputable def finish (i : Fin 3) (e : ℕ) (enc : ZMod n → Msg → ProbComp Ct)
    (A : ThresholdRSAThreeResidues.AType n Msg Ct) (bit : Bool) (k : ℤ × ℤ) : PMF Bool :=
  ProbComp.eval ((ProbOracleComp.simulate (ThresholdRSAThreeResidues.subOracle i k e enc) (A k)).run
    (ThresholdRSAThreeResidues.lr e enc bit))

noncomputable def boundedGame (w b : ℕ) (i : Fin 3) (e : ℕ) (enc : ZMod n → Msg → ProbComp Ct)
    (A : ThresholdRSAThreeResidues.AType n Msg Ct) (bit : Bool) :=
  ((((machine n w b).run (toBits w 0)).bind (fun s => finish i e enc A bit (decode w s))) true).toReal

theorem error {w : ℕ} (hw : 2*(n^2)≤2^w) (b : ℕ) (i : Fin 3) (e d : ℕ)
    (enc : ZMod n → Msg → ProbComp Ct) (h : ∀ x : ZMod n,(x^e)^d=x)
    (A : ThresholdRSAThreeResidues.AType n Msg Ct) (bit : Bool) :
    |ThresholdRSAThreeResidues.realGame i e d enc A bit-boundedGame w b i e enc A bit|≤
      (d:ℝ)/n^2 + 2*(n:ℝ)^2/2^b := by
  have old := ThresholdRSAThreeResidues.bit_error i e d enc h A bit
  have hd := experiment hw b (finish i e enc A bit)
  have hε : ENNReal.ofReal (2*(n:ℝ)^2/2^b) = 2*((n^2:ℕ):ℝ≥0∞)/2^b := by
    simp [ENNReal.ofReal_div_of_pos,ENNReal.ofReal_mul,ENNReal.ofReal_pow,show 0≤(n:ℝ) by positivity]
  rw [← hε] at hd
  have hh := hd.symm.abs_toReal_sub_le (by positivity) ({true} : Set Bool)
  rw [PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton,ideal (n:=n) i] at hh
  exact (abs_sub_le _ _ _).trans (add_le_add old hh)

end Foundations.ThresholdRSAMaskGame
