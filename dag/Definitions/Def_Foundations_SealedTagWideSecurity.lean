import Definitions.Def_Foundations_SealedTagWidePort
import Definitions.Def_Foundations_SealedTagSwitch

/-! Charge the online wide-pad machine directly to the real and ideal PRF experiments,
including the challenger's behavior on malformed raw requests. -/
namespace Foundations.SealedTagWideSecurity
open Cslib SigabaNeo Probability.PMF SealedTagSwitch
abbrev W := List Bool
def guarded {n m : ℕ} (f : PRF.Funs n m) (w : W) : W :=
  if w.length=n then PRF.funWord (f (PRF.wordFun n w)) else []
theorem keyedHost (s k n m : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n m) I)
    (key : BitString k) : PRF.evalOracle n (PRF.eval (params s k n m) I (PRF.funWord key)) =
      ParallelRuntimeVector.host (guarded (primitive s k n m I key)) := by
  funext q u
  by_cases h : q.2.length=n
  · have e := PRF.funWord_wordFun q.2
    rw [h] at e
    have hz := primitive_law s k n m I hf key (PRF.wordFun n q.2)
    rw [e] at hz
    simp [PRF.evalOracle,h,guarded,ParallelRuntimeVector.host,hz]
  · simp [PRF.evalOracle,h,guarded,ParallelRuntimeVector.host]
theorem tableHost {n m : ℕ} (f : PRF.Funs n m) :
    PRF.evalOracle n (PRF.applyFun f)=ParallelRuntimeVector.host (guarded f) := by
  funext q u
  by_cases h : q.2.length=n <;> simp [PRF.evalOracle,PRF.applyFun,ParallelRuntimeVector.host,guarded,h]
noncomputable def observer (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) (x : W) :=
  (SealedTagWidePort.machine v d L m hl A).fixInput x
noncomputable def play (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) (x : W) (f : PRF.Funs (v+d) m) :=
  A.runWith (ParallelRuntimeVector.host (SealedTagWidePort.expanded v d L m hl (guarded f))) x ()
theorem experiments (s k v d L m : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k (v+d) m) I)
    (hl : L≤2^d) (A : Machine 1) (x : W) :
    let p := params s k (v+d) m
    let M := observer v d L m hl A x
    let game := play v d L m hl A x
    PRF.prfExp p (PRF.realFun p I) M=(keyed s k (v+d) m I).bind game ∧
    PRF.prfExp p (PRF.idealFun p) M=(uniformOfFintype _).bind game := by
  intro p M game
  constructor
  · simp only [p,M,PRF.prfExp,PRF.realFun,keyed,uniformWord,BitString.uniformList,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext key
    change BitString k at key
    change (observer v d L m hl A x).runWith (PRF.evalOracle (v+d) (PRF.eval (params s k (v+d) m) I (PRF.funWord key))) _ ()=_
    rw [keyedHost s k (v+d) m I hf key,observer,Machine.runWith_fixInput,SealedTagWidePort.online] <;> rfl
  · simp only [p,M,PRF.prfExp,PRF.idealFun,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext f
    rw [tableHost,observer,Machine.runWith_fixInput,SealedTagWidePort.online] <;> rfl
theorem security (s k v d L m : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k (v+d) m) I)
    (hs : PRF.Secure (params s k (v+d) m) I) (hl : L≤2^d) (A : Machine 1) (x : W) :
    let game := play v d L m hl A x
    IndistBits s (fixFactor x.length*(SealedTagWidePort.overhead v d L m hl A*A.cost))
      (outputsOne ((keyed s k (v+d) m I).bind game)) (outputsOne ((uniformOfFintype _).bind game)) := by
  intro game
  obtain ⟨h₀,h₁⟩ := experiments s k v d L m I hf hl A x
  have hb := hs (observer v d L m hl A x)
  rw [h₀,h₁] at hb
  apply hb.trans
  exact_mod_cast (Machine.cost_fixInput_le (SealedTagWidePort.machine v d L m hl A) x).trans
    (Nat.mul_le_mul_left _ (SealedTagWidePort.cost ..))
end Foundations.SealedTagWideSecurity
