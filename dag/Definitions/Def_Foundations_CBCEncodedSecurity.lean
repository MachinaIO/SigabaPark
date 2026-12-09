import Definitions.Def_Foundations_CBCEncodedInputs
import Definitions.Def_Foundations_KeyedMachineRelay

/-! # Native CBC security for an injective prefix-free encoding of a binary message domain
Both the encoder and the variable-length CBC inner computation run on explicit
machines. The ideal collision term uses the original adversary clock. -/
namespace Foundations.CBCEncodedSecurity
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCEncodedInputs (request)
noncomputable def compiled (m n L : ℕ) (M : Machine) (A : Machine 1) (x : W) :=
  CBCVariableReduction.reduction n L x (KeyedMachineRelay.reduction M A (n*L+1) n)

theorem transfer (s κ m n L : ℕ) (hn : 0<n) (e : Block m ↪ CBCInput n L) (M : Machine) (A : Machine 1)
    (enc : ∀ q : W,q.length≤A.time → M.run q=PMF.pure (request e q)) (F : PMF (Block n → Block n)) :
    let p := PRFMAC.prfParams s κ m n
    let base := PRFMAC.prfParams s κ n n
    let C := compiled m n L M A (PRF.paramsWord p)
    PRF.prfExp base (F.map PRF.applyFun) C=PRF.prfExp p ((F.map (fun g => cbcMacFinite g ∘ e)).map PRF.applyFun) A := by
  dsimp only
  simp only [PRF.prfExp,PMF.bind_map,Function.comp_apply]
  apply congrArg (PMF.bind F)
  funext g
  let f := CBCFixedInputs.raw g
  let O := CBCVariableReduction.outer n L hn f
  let R := PRF.evalOracle m (PRF.applyFun (cbcMacFinite g ∘ e))
  have eq (q : Fin 1 × W) (u : Unit) : O (0,request e q.2) u=R q u := by
    simp only [O,CBCVariableReduction.outer,f,CBCEncodedInputs.oracle]
    by_cases h : q.2.length=m <;> simp [R,PRF.evalOracle,PRF.applyFun,h,Function.comp_def]
  have size (q : W) (u : Unit) (z : W × Unit) (hz : z ∈ (O (0,request e q) u).support) : z.1.length≤n := by
    rw [eq (0,q)] at hz
    by_cases h : q.length=m <;> simp [R,PRF.evalOracle,PRF.applyFun,h,Function.comp_def] at hz <;> rw [hz] <;> simp [PRF.funWord_length]
  let x := PRF.paramsWord (PRFMAC.prfParams s κ m n)
  change (CBCVariableReduction.reduction n L x _).runWith (PRF.evalOracle n (fun z => PMF.pure (f z))) _ ()=A.runWith R x ()
  rw [CBCVariableReduction.law n L hn f (fun z _ => PRF.funWord_length _) x]
  rw [(KeyedMachineRelay.law M (request e) A (n*L+1) n enc (fun q _ => CBCEncodedInputs.length e q) O size x ()).2]
  have st := Relay.runWith_stateMap R (EncodedPRFForward.joined O (request e)) (fun u => ((),u))
    (fun q u => by simp only [EncodedPRFForward.joined,eq q u]) (A.machine.runOracle A.time x) ()
  unfold Machine.runWith
  rw [st,PMF.map_comp]
  exact PMF.map_id _

theorem security (s κ m n L : ℕ) (hn : 0<n) (e : Block m ↪ CBCInput n L)
    (pf : ∀ x y : Block m,x≠y → ¬(cbcInputBlocks (e x)).IsPrefix (cbcInputBlocks (e y)))
    (M : Machine) (A : Machine 1) (enc : ∀ q : W,q.length≤A.time → M.run q=PMF.pure (request e q))
    (F : PMF (Block n → Block n)) :
    let p := PRFMAC.prfParams s κ m n
    let b := PRFMAC.prfParams s κ n n
    let H := (F.map (fun g => cbcMacFinite g ∘ e)).map PRF.applyFun
    let x := PRF.paramsWord p
    let C := compiled m n L M A x
    C.cost≤CBCVariableReduction.factor n L x * KeyedMachineRelay.overhead M A.time (n*L+1) n * A.cost ∧
      |outputsOne (PRF.prfExp p H A)-outputsOne (PRF.prfExp p (PRF.idealFun p) A)| ≤
        |outputsOne (PRF.prfExp b (F.map PRF.applyFun) C)-outputsOne (PRF.prfExp b (PRF.idealFun b) C)|+
        (A.time:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  let p := PRFMAC.prfParams s κ m n
  let b := PRFMAC.prfParams s κ n n
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let V := Probability.PMF.uniformOfFintype (Block m → Block n)
  let x := PRF.paramsWord p
  let C := compiled m n L M A x
  have real := transfer s κ m n L hn e M A enc F
  have rand := transfer s κ m n L hn e M A enc U
  have smooth := CBCEncodedInputs.smooth e pf A x
  have h := CBCFixedView.transfer s κ m n A (U.map (fun g => cbcMacFinite g ∘ e))
  have id := CBCFixedView.transfer s κ m n A V
  change outputsOne (PRF.prfExp p (PRF.idealFun p) A)=_ at id
  constructor
  · rw [Nat.mul_assoc]
    exact (CBCVariableReduction.cost _ _ _ _).trans (Nat.mul_le_mul_left _ (InlineFwd.cost_fwdMachine_le _ ..))
  · dsimp only at smooth h
    rw [←h,←id] at smooth
    change PRF.prfExp b (PRF.idealFun b) C=_ at rand
    rw [←rand] at smooth
    dsimp only at real ⊢
    rw [←real]
    exact (abs_sub_le _ _ _).trans (add_le_add_right smooth _)
end Foundations.CBCEncodedSecurity
