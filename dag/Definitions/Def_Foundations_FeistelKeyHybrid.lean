import Definitions.Def_Foundations_FeistelFixedHybrid
import Definitions.Def_Foundations_NonceCBCMaskHost

namespace Foundations.FeistelKeyHybrid
open SigabaNeo Cslib Crypto.LubyRackoff FeistelThreeGame
open FeistelNativeGame (bit)
open FeistelFixedHybrid (evaluator)
open Probability.PMF (uniformOfFintype)

abbrev Keys (k : ℕ) := Fin 3 → BitString k
abbrev Table (n : ℕ) := BitString n → BitString n
noncomputable def sources (s k n : ℕ) (I : Impl PRF.sig) (a : Keys k) := fun i => evaluator s k n I (a i)

def replace {k n : ℕ} (F : BitString k → Table n) (j : Fin 3) (a : Keys k) (g : Table n) (i : Fin 3) :=
  if i=j then g else F (a i)

noncomputable def stage (u s k n : ℕ) (I : Impl PRF.sig) (j : Fin 3) (a : Keys k) (A : Machine 1) (μ : PMF (Table n)) :=
  μ.bind fun g =>
    let T := replace (round s k n I) j a g
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun p => PMF.pure (feistel3 (T 0) (T 1) (T 2) p)) (observer u k n A)

noncomputable def D (u s k n : ℕ) (I : Impl PRF.sig) (j : Fin 3) (a : Keys k) (A : Machine 1) :=
  FeistelFixedHybrid.machine u k n (sources s k n I a) j A

private theorem point (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (a : Keys k) (g : Table n) (A : Machine 1) (w) :
    ((D u s k n I j a A).runWith (PRF.evalOracle n (PRF.applyFun g)) w ()).map bit =
    let T := replace (round s k n I) j a g
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun p => PMF.pure (feistel3 (T 0) (T 1) (T 2) p)) (observer u k n A) := by
  let T := replace (round s k n I) j a g
  have h := FeistelFixedHybrid.observed u k n hn (sources s k n I a) j
    (fun i => (FeistelFixedHybrid.keyed s k n I hf (a i)).1) T (by
      intro i ne x
      simpa only [sources,T,replace,ne,ite_false] using (FeistelFixedHybrid.keyed s k n I hf (a i)).2 x) A w
  have eq : PRF.applyFun g=(fun w => PMF.pure (FeistelHybridExperiment.lift T j w)) := by
    funext w;simp [PRF.applyFun,FeistelHybridExperiment.lift,T,replace]
  rw [eq];exact h

theorem real (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (a : Keys k) (A : Machine 1) :
    let p := params s k n
    (PRF.prfExp p (PRF.realFun p I) (D u s k n I j a A)).map bit =
      stage u s k n I j a A ((uniformOfFintype (BitString k)).map (round s k n I)) := by
  dsimp only
  unfold PRF.prfExp PRF.realFun stage
  change ((uniformOfFintype (BitString k)).map PRF.funWord |>.map _ |>.bind _ |>.map bit)=_
  rw [PMF.map_bind,PMF.bind_map,PMF.bind_map,PMF.bind_map]
  congr 1
  funext key
  have eq : PRF.evalOracle n (PRF.eval (params s k n) I (PRF.funWord key))=PRF.evalOracle n (PRF.applyFun (round s k n I key)) := by
    apply PRPSwitch.evalOracle_congr
    intro x hx
    have raw : PRF.funWord (PRF.wordFun n x)=x := hx ▸ PRF.funWord_wordFun _
    have h := round_run s k n I hf key (PRF.wordFun n x)
    rw [raw] at h;exact h
  change ((D u s k n I j a A).runWith (PRF.evalOracle n (PRF.eval _ _ _)) _ ()).map bit=_
  rw [eq]
  exact point u s k n I hn hf j a _ A _

theorem ideal (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (a : Keys k) (A : Machine 1) :
    let p := params s k n
    (PRF.prfExp p (PRF.idealFun p) (D u s k n I j a A)).map bit =
      stage u s k n I j a A (uniformOfFintype (Table n)) := by
  dsimp only
  rw [PRF.prfExp,PRF.idealFun,PMF.map_bind,PMF.bind_map,stage]
  congr 1
  funext g
  exact point u s k n I hn hf j a _ A _

theorem gap (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (A : Machine 1) :
    let p := params s k n
    let K := uniformOfFintype (Keys k)
    let fixed := (uniformOfFintype (BitString k)).map (round s k n I)
    ∃ a : Keys k, let B := D u s k n I j a A
      B.cost≤FeistelFixedHybrid.factor u k n (sources s k n I a) j A*A.cost ∧
      |prob (K.bind fun keys => stage u s k n I j keys A fixed) (·=true)-
        prob (K.bind fun keys => stage u s k n I j keys A (uniformOfFintype (Table n))) (·=true)|≤
      |outputsOne (PRF.prfExp p (PRF.realFun p I) B)-outputsOne (PRF.prfExp p (PRF.idealFun p) B)| := by
  classical
  intro p K fixed
  let X := fun a => stage u s k n I j a A fixed
  let Y := fun a => stage u s k n I j a A (uniformOfFintype (Table n))
  let score := fun a => |prob (X a) (·=true)-prob (Y a) (·=true)|
  obtain ⟨a,_,best⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  refine ⟨a,FeistelFixedHybrid.cost ..,?_⟩
  have avg := CSKit.abs_outer_bind_sub_le K X Y {true} (fun a' _ => best a' (Finset.mem_univ _))
  have obs (m : PMF (List Bool × Unit)) : prob (m.map bit) (·=true)=outputsOne m := by
    unfold prob outputsOne
    rw [PMF.toOuterMeasure_map_apply]
    congr 2
    ext z;simp [bit,Set.preimage]
  have r := real u s k n I hn hf j a A
  have i := ideal u s k n I hn hf j a A
  change _≤|outputsOne _-outputsOne _|
  rw [←obs,←obs,r,i]
  exact avg

end Foundations.FeistelKeyHybrid
