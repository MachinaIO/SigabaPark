import Definitions.Def_Foundations_PRGPar_RedP
import Definitions.Def_Foundations_Impl_GGM_HMain
import Definitions.Def_Foundations_Impl_GGM_Uniform

/-! # Uniform cost accounting for the parallel generator and reduction
The index selector contains n literal comparisons of width t. All coefficients
below are polynomials in the public lengths, independent of the PRG and adversary.
-/
set_option maxHeartbeats 4000000

namespace Foundations.PRGParP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GGMHM GlueP ElGamalM PRGPar PRGIndexP HashSignU

def coreBd (p : PRG.Params) (n sb t : ℕ) :=
  200*(cap p n sb+t+n+n*p.seedLen+p.seedLen+p.outLen+(PRG.paramsWord p).length+
    (PRG.paramsWord (parParams p n sb)).length+1) + n*(5*t+7+(2*(n*p.outLen)+2*p.outLen+n+5))

theorem pc_pack (p : PRG.Params) (B : ℕ) :
    pcount (pack p B) = (PRG.paramsWord p).length+2*p.seedLen+6*(5*B+2)+5 := by
  simp [pack,pcount,pcount_mvL,pcount_putW,pcount_frmL]; ring

theorem pcs (p : PRG.Params) (n sb t : ℕ) :
    pcount (prepQ p (cap p n sb)) ≤ coreBd p n sb t ∧
    pcount (stepQ p (cap p n sb)) ≤ coreBd p n sb t ∧
    (∀ adv, pcount (finQ (outputPrefix p n sb adv) (cap p n sb)) ≤ coreBd p n sb t) ∧
    pcount (sampleQ p n t (cap p n sb)) ≤ coreBd p n sb t := by
  have hb (i : ℕ) (hi : i < n) : pcount (initial p.outLen i) ≤ 2*(n*p.outLen)+2*p.outLen+n+5 := by
    have h := Nat.mul_le_mul_right p.outLen hi.le
    simp [initial,pcount,pcount_mvL,pcount_putW]; omega
  have h := pc_select t (initial p.outLen) (defaultInit n) n _ hb
  have hd : pcount (defaultInit n) = n+2 := by simp [defaultInit,pcount,pcount_putW]; omega
  rw [hd] at h
  refine ⟨?_,?_,?_,?_⟩
  · simp [coreBd,prepQ,pcount,pc_pack]; omega
  · simp [coreBd,stepQ,pcount,pcount_rdN,pcount_dropL,pc_pack]; omega
  · intro adv; cases adv <;> simp [coreBd,finQ,outputPrefix,pcount,pcount_putW,pcount_frmL] <;> omega
  · simp only [coreBd,sampleQ,pcount,pcount_mvL,pc_pack]; omega

def glueBd (p : PRG.Params) (n sb t : ℕ) :=
  KM * (cap p n sb + 4*(8*cap p n sb+2) + 3*(t+(n*p.seedLen+n*p.outLen)) +
    coreBd p n sb t + 3)^2

theorem glue_costs (p : PRG.Params) (n sb t : ℕ) :
    (prepMP p n sb).cost ≤ glueBd p n sb t ∧ (stepMP p n sb).cost ≤ glueBd p n sb t ∧
    (∀ b, (finMP p n sb b).cost ≤ glueBd p n sb t) ∧ (sampMP p n sb t).cost ≤ glueBd p n sb t := by
  obtain ⟨a,b,c,d⟩ := pcs p n sb t
  have det (ins' : List (Fin 42)) (hi : ins'.length ≤ 4) {Q : Prog 42} (hl : Q.LoopFree)
      (hq : pcount Q ≤ coreBd p n sb t) :
      (parseM ins' Q (cap p n sb) (cap p n sb)).cost ≤ glueBd p n sb t := by
    apply (cost_parseM_le _ hl _ _).trans
    unfold glueBd; apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
    have := Nat.mul_le_mul_right (8*cap p n sb+2) hi
    omega
  refine ⟨det _ (by decide) (lf_prepQ ..) a,det _ (by decide) (lf_stepQ ..) b,
    fun i => det _ (by decide) (lf_finQ ..) (c i),?_⟩
  refine (cost_parseCM_le [1,2] _ (lf_sampleQ ..) _ _).trans ?_
  unfold glueBd; apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp only [List.length_cons,List.length_nil]; omega

def loopBd (p : PRG.Params) (n sb t : ℕ) :=
  KL * (cap p n sb + n + glueBd p n sb t + glueBd p n sb t + 1)^8

def constantBd (p : PRG.Params) (n sb : ℕ) :=
  (KM + 6 * 3^42 * 65 * 241) * (2*(PRG.paramsWord (parParams p n sb)).length + 7)^2

def allBd (p : PRG.Params) (n sb t : ℕ) :=
  500000 * (500000 * glueBd p n sb t * loopBd p n sb t) +
    500000 * constantBd p n sb

theorem factor_costs (p : PRG.Params) (n sb t : ℕ) (g : Impl PRG.sig) (A : Machine) :
    PRG.cost (implP p n sb g) ≤ allBd p n sb t * PRG.cost g^6 ∧
    (advM p n sb t (g.machine PRG.Alg.gen) A).cost ≤ allBd p n sb t * PRG.cost g^6 * A.cost := by
  obtain ⟨hp,hs,hf,hr⟩ := glue_costs p n sb t
  let G := g.machine PRG.Alg.gen
  have hG : 1 ≤ G.cost^6 := Nat.one_le_pow _ _ G.one_le_cost
  have hl (b : Bool) : (MLoop.loopMachine G (stepMP p n sb) (finMP p n sb b) (cap p n sb) n).cost ≤
      loopBd p n sb t * G.cost^6 := by
    refine (MLoop.cost_loopMachine_le_pow ..).trans (Nat.mul_le_mul_right _ ((loopC_le ..).trans ?_))
    unfold loopBd; gcongr <;> exact hf b
  have hz : (wordMP (encodeTuple [[]])).cost ≤ constantBd p n sb := by
    refine (cost_wordMP _).trans ?_; unfold constantBd; apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
    simp [encodeTuple_single]
  have ha : (wordMP (PRG.challengeWord (parParams p n sb) [])).cost ≤ constantBd p n sb := by
    refine (cost_wordMP _).trans ?_; unfold constantBd; apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
    simp [PRG.challengeWord,PRFMAC.length_two]
  have mult (P : Machine) (b : Bool) (hP : P.cost ≤ glueBd p n sb t) :
      (P.andThenLin (MLoop.loopMachine G (stepMP p n sb) (finMP p n sb b) (cap p n sb) n)).cost ≤
      (500000*glueBd p n sb t*loopBd p n sb t) * G.cost^6 := by
    refine (Machine.cost_andThenLin_le_mul ..).trans ?_
    calc _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) (hl b)
         _ = _ := by ring
  have c : constantBd p n sb ≤ allBd p n sb t := by unfold allBd; omega
  have d : 500000 * (500000*glueBd p n sb t*loopBd p n sb t) ≤ allBd p n sb t := by unfold allBd; omega
  have e : 500000*constantBd p n sb ≤ allBd p n sb t := by unfold allBd; omega
  change ((implP p n sb g).machine PRG.Alg.gen).cost ≤ allBd p n sb t * G.cost^6 ∧ _
  constructor
  · simp only [implP]
    split_ifs
    · exact (hz.trans c).trans (Nat.le_mul_of_pos_right _ hG)
    · exact (mult _ false hp).trans (Nat.mul_le_mul_right _ (by omega))
  · unfold advM
    split_ifs
    · refine (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ ?_)
      exact ((Nat.mul_le_mul_left _ ha).trans e).trans (Nat.le_mul_of_pos_right _ hG)
    · refine (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ ?_)
      calc _ ≤ 500000*((500000*glueBd p n sb t*loopBd p n sb t)*G.cost^6) :=
                 Nat.mul_le_mul_left _ (mult _ true hr)
           _ = (500000*(500000*glueBd p n sb t*loopBd p n sb t))*G.cost^6 := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ d

def size (p : PRG.Params) (n sb t : ℕ) := p.seedLen+p.outLen+p.secBits+n+t+sb+1

theorem costs_uniform : ∃ K D : ℕ, ∀ (p : PRG.Params) (n sb t : ℕ),
    allBd p n sb t ≤ K * size p n sb t ^ D := by
  apply Exists.intro; apply Exists.intro; intro p n sb t
  have hS : 1 ≤ size p n sb t := by unfold size; omega
  have h1 : p.seedLen ≤ 1*size p n sb t^1 := by simp [size]; omega
  have h2 : p.outLen ≤ 1*size p n sb t^1 := by simp [size]; omega
  have h3 : p.secBits ≤ 1*size p n sb t^1 := by simp [size]; omega
  have h5 : n ≤ 1*size p n sb t^1 := by simp [size]; omega
  have h6 : sb ≤ 1*size p n sb t^1 := by simp [size]; omega
  have h7 : t ≤ 1*size p n sb t^1 := by simp [size]; omega
  unfold allBd loopBd glueBd coreBd constantBd cap
  simp only [← GGMU.len_pw,parParams]
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hS | exact pc _)

end Foundations.PRGParP
