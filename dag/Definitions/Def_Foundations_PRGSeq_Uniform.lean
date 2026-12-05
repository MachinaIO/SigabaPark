import Definitions.Def_Foundations_PRGSeq_LoopP
import Definitions.Def_Foundations_Impl_GGM_HMain
import Definitions.Def_Foundations_Impl_GGM_Uniform

/-! # Uniform cost accounting for the sequential generator and reduction
The index selector contains n literal comparisons of width t. All coefficients
below are polynomials in the public lengths, independent of the PRG and adversary.
-/
set_option maxHeartbeats 4000000

namespace Foundations.PRGSeqP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GGMHM GlueP ElGamalM PRGSeq PRGIndexP HashSignU

def coreBd (p : PRG.Params) (m n sb t : ℕ) :=
  200 * (cap p m n sb + t + m + n + n*m + (PRG.paramsWord p).length +
    (PRG.paramsWord (seqParams p m n sb)).length + 1) +
    n * (5*t + 7 + (2*(n*m)+2*m+n+5))

theorem pc_pack (pw : List Bool) (B : ℕ) :
    pcount (pack pw B) = pw.length + 7*(5*B+2)+5 := by
  simp [pack,pcount,pcount_putW,pcount_frmL]; ring

theorem pc_initial (m n j : ℕ) (h : j < n) :
    pcount (initial m n j) ≤ 2*(n*m)+2*m+n+5 := by
  have := Nat.mul_le_mul_right m h.le
  simp [initial,pcount,pcount_putW,pcount_mvL]; omega

theorem pcs (p : PRG.Params) (m n sb t : ℕ) :
    pcount (prepQ p n (cap p m n sb)) ≤ coreBd p m n sb t ∧
    pcount (stepQ p m (cap p m n sb)) ≤ coreBd p m n sb t ∧
    (∀ adv : Bool, pcount (finalQ (if adv then some (PRG.paramsWord (seqParams p m n sb))
      else none) (cap p m n sb)) ≤ coreBd p m n sb t) ∧
    pcount (sampleQ p m n t (cap p m n sb)) ≤ coreBd p m n sb t := by
  have h := pc_select t (initial m n) defaultInit n _ (pc_initial m n)
  change pcount (select t (initial m n) defaultInit n) ≤ 2 + n * _ at h
  refine ⟨?_,?_,?_,?_⟩
  · simp [coreBd,prepQ,pcount,pcount_putW,pc_pack]; omega
  · simp [coreBd,stepQ,unpack,updateQ,Prog.nop,pcount,pcount_rdN,pcount_rdL,pcount_mvL,pc_pack]; omega
  · intro adv; cases adv <;> simp [coreBd,finalQ,unpack,pcount,pcount_rdL,pcount_putW,pcount_mvL,pcount_frmL] <;> omega
  · simp only [coreBd,sampleQ,pcount,pcount_mvL,pc_pack]
    omega

def glueBd (p : PRG.Params) (m n sb t : ℕ) :=
  KM * (cap p m n sb + 2*(8*cap p m n sb+2) + 3*(t+(n*m+p.seedLen)) +
    coreBd p m n sb t + 3)^2

theorem cost_mach_le {Q : Prog 42} (hl : Q.LoopFree) (p : PRG.Params) (m n sb t : ℕ)
    (h : pcount Q ≤ coreBd p m n sb t) :
    (mach Q (cap p m n sb)).cost ≤ glueBd p m n sb t := by
  apply (cost_parseM_le [1,2] hl _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [List.length_cons,List.length_nil]; omega

theorem glue_costs (p : PRG.Params) (m n sb t : ℕ) :
    (prepMP p m n sb).cost ≤ glueBd p m n sb t ∧
    (stepMP p m n sb).cost ≤ glueBd p m n sb t ∧
    (∀ b, (finalMP p m n sb b).cost ≤ glueBd p m n sb t) ∧
    (sampMP p m n sb t).cost ≤ glueBd p m n sb t := by
  obtain ⟨a,b,c,d⟩ := pcs p m n sb t
  refine ⟨cost_mach_le (lf_prepQ ..) _ _ _ _ _ a, cost_mach_le (lf_stepQ ..) _ _ _ _ _ b,
    fun adv => cost_mach_le (lf_finalQ ..) _ _ _ _ _ (c adv),?_⟩
  refine (cost_parseCM_le [1,2] _ (lf_sampleQ ..) _ _).trans ?_
  unfold glueBd
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [List.length_cons,List.length_nil]; omega

def loopBd (p : PRG.Params) (m n sb t : ℕ) :=
  KL * (stBound p n (n*m) + n + glueBd p m n sb t + glueBd p m n sb t + 1)^8

def constantBd (p : PRG.Params) (m n sb : ℕ) :=
  (KM + 6 * 3^42 * 65 * 241) * (2*(PRG.paramsWord (seqParams p m n sb)).length + 7)^2

def allBd (p : PRG.Params) (m n sb t : ℕ) :=
  500000 * (500000 * glueBd p m n sb t * loopBd p m n sb t) +
    500000 * constantBd p m n sb

theorem factors_le (p : PRG.Params) (m n sb t : ℕ) :
    seqLoopCP p m n sb ≤ allBd p m n sb t ∧ redLoopFP p m n sb t ≤ allBd p m n sb t := by
  obtain ⟨hp,hs,hf,hr⟩ := glue_costs p m n sb t
  have hl (b : Bool) : MLoop.loopC (stepMP p m n sb) (finalMP p m n sb b)
      (stBound p n (n*m)) n ≤ loopBd p m n sb t := by
    refine (loopC_le _ _ _ _).trans ?_
    unfold loopBd; gcongr <;> exact hf b
  have hz : (wordMP (encodeTuple [[]])).cost ≤ constantBd p m n sb := by
    refine (cost_wordMP _).trans ?_; unfold constantBd
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [encodeTuple_single,Prog.length_frame]
  have ha : (wordMP (PRG.challengeWord (seqParams p m n sb) [])).cost ≤ constantBd p m n sb := by
    refine (cost_wordMP _).trans ?_; unfold constantBd
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [PRG.challengeWord,PRFMAC.length_two]
  unfold seqLoopCP redLoopFP allBd
  constructor
  · have h := Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hp) (hl false)
    omega
  · gcongr <;> first | exact hl true | assumption

def size (p : PRG.Params) (m n sb t : ℕ) := p.seedLen+p.outLen+p.secBits+m+n+t+sb+1

theorem costs_uniform : ∃ K D : ℕ, ∀ (p : PRG.Params) (m n sb t : ℕ),
    allBd p m n sb t ≤ K * size p m n sb t ^ D := by
  apply Exists.intro; apply Exists.intro; intro p m n sb t
  have hS : 1 ≤ size p m n sb t := by unfold size; omega
  have h1 : p.seedLen ≤ 1*size p m n sb t^1 := by simp [size]; omega
  have h2 : p.outLen ≤ 1*size p m n sb t^1 := by simp [size]; omega
  have h3 : p.secBits ≤ 1*size p m n sb t^1 := by simp [size]; omega
  have h4 : m ≤ 1*size p m n sb t^1 := by simp [size]; omega
  have h5 : n ≤ 1*size p m n sb t^1 := by simp [size]; omega
  have h6 : sb ≤ 1*size p m n sb t^1 := by simp [size]; omega
  have h7 : t ≤ 1*size p m n sb t^1 := by simp [size]; omega
  unfold allBd loopBd glueBd coreBd constantBd cap stBound restBound
  simp only [← GGMU.len_pw,seqParams]
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hS | exact pc _)

end Foundations.PRGSeqP
