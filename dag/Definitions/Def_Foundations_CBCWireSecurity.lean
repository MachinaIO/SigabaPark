import Definitions.Def_Foundations_CBCWireReduction

/-! # CBC is a PRF for adaptive prefix-free adversaries (Boneh–Shoup Theorem 6.3, p. 226)
Each fixed-coin run must be prefix-free on its own branch and use at most Q
admitted queries. The concrete smoothing loss is Q²L²/(2·2ⁿ). -/
set_option maxHeartbeats 1200000
namespace Foundations.CBCWireSecurity
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashComposeMachineSwitch (win)
open CBCWireCodec (codec)
open CBCWireReduction (compiled factor)

def Safe {n L : ℕ} (hn : 0<n) (A : Machine 1) (x : W) (Q : ℕ) :=
  ∀ ω (f : CBCInput n L → Block n),
    let a := ProbOracleComp.fixCoins (program (codec n L hn) A x) ω
    CBCPrefixFree (transcript f a).2 ∧ (transcript f a).2.length≤Q

theorem smooth (n L Q : ℕ) (hn : 0<n) (A : Machine 1) (x : W) (safe : Safe (L:=L) hn A x Q) :
    let c := codec n L hn
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (CBCInput n L → Block n)
    |win c A x (U.map cbcMacFinite)-win c A x V|≤(Q:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  let c := codec n L hn
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let V := Probability.PMF.uniformOfFintype (CBCInput n L → Block n)
  dsimp only
  unfold win
  rw [CarterWegman.prob_true,CarterWegman.prob_true]
  have cv (F : PMF (CBCInput n L → Block n)) : F.bind (output c A x) = _ := view c A x F id
  rw [cv,cv]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
  intro ω
  let t := ProbOracleComp.fixCoins (program c A x) ω
  have adm : CBCAdmissible Q t := fun f => safe ω f
  have h := CBCSharpAdaptive.adaptive n Q L (PMF.pure t) (by
    intro a ha
    have mem := (PMF.mem_support_iff _ _).2 ha
    simp only [PMF.mem_support_pure_iff] at mem
    subst a
    exact adm)
  simpa [cbcRealSuccess,cbcIdealSuccess,transcript,cbcQueryRun,PMF.map_comp,Function.comp_def,U,V,t,c] using h

theorem transfer (s κ n L : ℕ) (hn : 0<n) (A : Machine 1) (x : W) (F : PMF (Block n → Block n)) :
    let b := PRFMAC.prfParams s κ n n
    outputsOne (PRF.prfExp b (F.map PRF.applyFun) (compiled n L A x)) =
      win (codec n L hn) A x (F.map cbcMacFinite) := by
  dsimp only
  rw [HashExtensionPair.obs,PRF.prfExp,PMF.bind_map,PMF.map_bind,win,PMF.bind_map]
  apply congrArg (fun d : PMF Bool => prob d (·=true))
  apply congrArg (PMF.bind F)
  funext g
  change ((compiled n L A x).runWith (PRF.evalOracle n (PRF.applyFun g)) _ ()).map _ = _
  rw [CBCWireReduction.law]
  rfl

theorem security (s κ n L Q : ℕ) (hn : 0<n) (A : Machine 1) (x : W) (safe : Safe (L:=L) hn A x Q)
    (F : PMF (Block n → Block n)) :
    let b := PRFMAC.prfParams s κ n n
    let C := compiled n L A x
    let c := codec n L hn
    let V := Probability.PMF.uniformOfFintype (CBCInput n L → Block n)
    C.cost≤factor n L A x*A.cost ∧
      |win c A x (F.map cbcMacFinite)-win c A x V| ≤
      |outputsOne (PRF.prfExp b (F.map PRF.applyFun) C)-outputsOne (PRF.prfExp b (PRF.idealFun b) C)|+
        (Q:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  have h := smooth n L Q hn A x safe
  have real := transfer s κ n L hn A x F
  have ideal := transfer s κ n L hn A x (Probability.PMF.uniformOfFintype (Block n → Block n))
  dsimp only at real ideal h ⊢
  refine ⟨CBCWireReduction.cost ..,?_⟩
  rw [←real]
  change outputsOne (PRF.prfExp (PRFMAC.prfParams s κ n n) (PRF.idealFun (PRFMAC.prfParams s κ n n)) (compiled n L A x))=_ at ideal
  rw [←ideal] at h
  exact (abs_sub_le _ _ _).trans (add_le_add_right h _)
end Foundations.CBCWireSecurity
