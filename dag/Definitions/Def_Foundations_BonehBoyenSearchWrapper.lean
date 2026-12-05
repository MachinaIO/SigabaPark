import Definitions.Def_Foundations_BonehBoyenDBDHWrapper

/-! # Clocked adapters for the auxiliary-power signature assumptions

The tape splits the power sequence into individual fields and frames each
auxiliary twist point. The target predicate is inherited unchanged from
the committed assumption, including canonical encoding in the q-SDH game.
-/
namespace Foundations.BonehBoyen.SearchWrapper
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing
open RSAHashStages RSAHashWires ShamirRoot

def lengths (g : Group) (d : ℕ) (strongDH : Bool) :=
  List.replicate d (CurvePoint.size g.curve) ++ List.replicate (if strongDH then 1 else 3) (4*g.curve.width+1)

noncomputable def format (ks : List ℕ) := routeN ks.sum [] (tuple (DBDHWrapper.slices 0 ks))
def factor (ks : List ℕ) := 500000*RSAHashWires.bound ks.sum (width ks.sum [] (tuple (DBDHWrapper.slices 0 ks)))

theorem format_run (ws : List Word) (ks : List ℕ) (h : ws.map List.length=ks) :
    (format ks).M.run ws.flatten=PMF.pure (encodeTuple ws) := by
  subst ks
  rw [format,routeN,routing _ _ _ _ (by rw [List.length_flatten])]
  simp only [eval_tuple,unpack]
  rw [DBDHWrapper.split_law _ _ _ (by simp)]

theorem twistLen (g : Group) (v : ℕ) : (g.g2 v).length=4*g.curve.width+1 := by
  unfold Params.g2
  cases g.smul2 v g.gen2 <;> simp [Params.encTwist,Params.enc2,DLog.bitsLE] <;> omega

def powersList (g : Group) (d a : ℕ) := (List.range d).map fun i => g.g1 (DLog.powMod a (i+1) g.q)
theorem powerLengths (g : Group) (d a : ℕ) :
    (powersList g d a).map List.length=List.replicate d (CurvePoint.size g.curve) := by
  have h (v : ℕ) : (g.g1 v).length=CurvePoint.size g.curve := CurvePoint.point_len ..
  simp [powersList,List.map_map,Function.comp_def,h]
theorem powerConcat (g : Group) (d a : ℕ) : (powersList g d a).flatten = powers g a d := by
  simp [powersList,powers,List.flatMap_def]

def tailFields (g : Group) (d a h : ℕ) (sdh : Bool) :=
  if sdh then [g.g2 a] else [g.g2 a,g.g2 h,g.g2 (h*DLog.powMod a (d+2) g.q%g.q)]
def fields (g : Group) (d a h : ℕ) (sdh : Bool) := powersList g d a ++ tailFields g d a h sdh

theorem layout (g : Group) (d a h : ℕ) (sdh : Bool) :
    (fields g d a h sdh).map List.length=lengths g d sdh := by
  cases sdh <;> simp [fields,tailFields,lengths,powerLengths,twistLen]

noncomputable def wrapper (ks : List ℕ) (A : Machine) := (format ks).M.andThenLin A
theorem cost (ks : List ℕ) (A : Machine) : (wrapper ks A).cost ≤ factor ks*A.cost :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (format ks).cost))

/-- The framing machine preserves the solver's success for arbitrary
correlations between fields and the acceptable-answer set. -/
theorem success {α : Type} (μ : PMF α) (ws : α → List Word) (ok : α → Set Word)
    (ks : List ℕ) (hlen : ∀ v, (ws v).map List.length=ks) (A : Machine) :
    (wrapper ks A).solveProb (μ.map fun v => ((ws v).flatten,ok v)) =
      A.solveProb (μ.map fun v => (encodeTuple (ws v),ok v)) := by
  rw [NumberKit.solveProb_eq,NumberKit.solveProb_eq,NumberKit.tsum_map_mul,NumberKit.tsum_map_mul]
  congr 1
  apply tsum_congr
  intro v
  simp only [wrapper,Machine.run_andThenLin,format_run _ _ (hlen v),PMF.pure_bind]

def sdhOK (g : Group) (a : ℕ) : Set Word := {w | ∃ c < g.q, (a+c)%g.q≠0 ∧
  w=g.curve.desc.encScalar c ++ g.g1 (DLog.powMod (a+c) (g.q-2) g.q)}

noncomputable def qGame (g : Group) (d : ℕ) : SearchLaw :=
  (scalar g).map fun a => (encodeTuple (fields g d a 0 true),sdhOK g a)

theorem qGain (g : Group) (d : ℕ) (divisors : List ℕ) (A : Machine) :
    (qSDH.problem ⟨g,d,divisors⟩).gain (wrapper (lengths g d true) A) = A.solveProb (qGame g d) := by
  apply Eq.trans _ (success (scalar g) (fun a => fields g d a 0 true) (sdhOK g) _ (fun _ => layout ..) A)
  change (wrapper _ _).solveProb _ = (wrapper _ _).solveProb _
  congr 1
  simp [sdhLaw,fields,tailFields,sdhOK,powerConcat]

noncomputable def joint (g : Group) : PMF (ℕ × ℕ) :=
  (scalar g).bind fun a => (scalar g).map fun h => (a,h)
def dOK (g : Group) (d : ℕ) (z : ℕ × ℕ) : Set Word := {g.gt (z.2*DLog.powMod z.1 (d+1) g.q%g.q)}
noncomputable def dGame (g : Group) (d : ℕ) : SearchLaw :=
  (joint g).map fun z => (encodeTuple (fields g d z.1 z.2 false),dOK g d z)

theorem dGain (g : Group) (d : ℕ) (divisors : List ℕ) (A : Machine) :
    (dCDH.problem ⟨g,d,divisors⟩).gain (wrapper (lengths g d false) A) = A.solveProb (dGame g d) := by
  apply Eq.trans _ (success (joint g) (fun z => fields g d z.1 z.2 false) (dOK g d) _ (fun _ => layout ..) A)
  change (wrapper _ _).solveProb _ = (wrapper _ _).solveProb _
  congr 1
  simp [dCDHLaw,fields,tailFields,dOK,joint,powerConcat,List.append_assoc,PMF.map_bind,PMF.map_comp,
    Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.map,Function.comp_def]

theorem qBits (g : Group) (d H s : ℕ) (divisors : List ℕ) (hard : qSDH.HardAt ⟨g,d,divisors⟩ H)
    (budget : 2^s * factor (lengths g d true) ≤ 2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (qGame g d)) := by
  have h := hard (wrapper (lengths g d true) A)
  rw [qGain] at h
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simp) (cost _ A) h
  simp only [one_mul,mul_zero,add_zero]
  exact_mod_cast budget

theorem dBits (g : Group) (d H s : ℕ) (divisors : List ℕ) (hard : dCDH.HardAt ⟨g,d,divisors⟩ H)
    (budget : 2^s * factor (lengths g d false) ≤ 2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (dGame g d)) := by
  have h := hard (wrapper (lengths g d false) A)
  rw [dGain] at h
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simp) (cost _ A) h
  simp only [one_mul,mul_zero,add_zero]
  exact_mod_cast budget

end Foundations.BonehBoyen.SearchWrapper
