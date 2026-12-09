import Definitions.Def_Foundations_FeistelCacheTables
import Definitions.Def_Foundations_FeistelKeyHybrid

namespace Foundations.FeistelAdaptiveHybrid
open SigabaNeo Cslib Crypto.LubyRackoff FeistelThreeGame
open FeistelKeyHybrid (Table Keys sources)
open FeistelHybridSecurity (Tables)
open FeistelNativeGame (bit)
open FeistelHybridRounds (W)
open Probability.PMF (uniformOfFintype)

def family {n : ℕ} (base random : Tables n) (j : Fin 3) (v : Table n) (i : Fin 3) :=
  if i=j then v else if i<j then random i else base i

noncomputable def observe (u k n : ℕ) (A : Machine 1) (T : Tables n) :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun p => PMF.pure (feistel3 (T 0) (T 1) (T 2) p))
    (observer u k n A)

noncomputable def D (u s k n : ℕ) (I : Impl PRF.sig) (a : Keys k) (j : Fin 3) (A : Machine 1) :=
  (FeistelCacheMachine.machine n (sources s k n I a) j (FeistelHybridChallenger.machine n A)).fixInput
    (BlockCipher.paramsWord (bcParams u k n))
noncomputable def factor (u s k n : ℕ) (I : Impl PRF.sig) (a : Keys k) (j : Fin 3) (A : Machine 1) :=
  fixFactor (BlockCipher.paramsWord (bcParams u k n)).length *
    (FeistelCacheMachine.factor (FeistelHybridChallenger.machine n A).time n (sources s k n I a) j * FeistelHybridChallenger.factor n)

theorem cost (u s k n : ℕ) (I : Impl PRF.sig) (a : Keys k) (j : Fin 3) (A : Machine 1) :
    (D u s k n I a j A).cost≤factor u s k n I a j A*A.cost := by
  unfold factor;rw [Nat.mul_assoc,Nat.mul_assoc]
  exact (Machine.cost_fixInput_le ..).trans (Nat.mul_le_mul_left _
    ((FeistelCacheMachine.cost ..).trans (Nat.mul_le_mul_left _ (FeistelHybridChallenger.cost ..))))

theorem point (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (a : Keys k) (g : Table n) (A : Machine 1) (x : W) :
    ((D u s k n I a j A).runWith (PRF.evalOracle n (PRF.applyFun g)) x ()).map bit =
      (uniformOfFintype (Tables n)).bind fun t => observe u k n A (family (fun i => round s k n I (a i)) t j g) := by
  let M := sources s k n I a
  let v := fun w : W => if w.length=n then PRF.funWord (g (PRF.wordFun n w)) else []
  let y := BlockCipher.paramsWord (bcParams u k n)
  let B := FeistelHybridChallenger.machine n A
  choose fs hfs using fun i q => ElGamalM.run_pure_of_det (M i) (FeistelFixedHybrid.keyed s k n I hf (a i)).1 q
  have eq : PRF.evalOracle n (PRF.applyFun g)=FeistelCacheTables.host v := by
    funext q st;by_cases e : q.2.length=n <;> simp [v,PRF.evalOracle,PRF.applyFun,FeistelCacheTables.host,e]
  have hh := FeistelCacheTables.eager n M fs hfs j v (by
    intro w;by_cases e : w.length=n <;> simp [v,e,PRF.funWord_length]) B y
  rw [D,Machine.runWith_fixInput,eq]
  have test := congrArg (PMF.map (fun w : W => decide (w=[true]))) hh
  simp only [PMF.map_comp,PMF.map_bind] at test
  apply test.trans
  apply Probability.PMF.bind_congr_on_support
  intro t _
  let T := family (fun i => round s k n I (a i)) t j g
  let f := FeistelCacheTables.mixed n fs j v t
  have same (i : Fin 3) (w : W) (l : w.length=n) : f i w=FeistelHybridExperiment.lift T i w := by
    by_cases e : i=j <;> by_cases lo : i<j <;>
      simp [f,v,T,family,FeistelCacheTables.mixed,FeistelHybridExperiment.lift,e,lo,l]
    all_goals
      have raw : PRF.funWord (PRF.wordFun n w)=w := l ▸ PRF.funWord_wordFun _
      have h := (FeistelFixedHybrid.keyed s k n I hf (a i)).2 (PRF.wordFun n w)
      change (M i).run _=_ at h
      rw [raw,hfs] at h
      have mem : fs i w ∈ (PMF.pure (PRF.funWord (round s k n I (a i) (PRF.wordFun n w)))).support := by rw [←h];simp
      exact (PMF.mem_support_pure_iff ..).mp mem
  have out : FeistelHybridChallenger.outer n f=FeistelHybridChallenger.outer n (FeistelHybridExperiment.lift T) := by
    funext q st;unfold FeistelHybridChallenger.outer;rw [FeistelFixedHybrid.agree n _ _ same]
  change (B.runWith (FeistelHybridRounds.oracle f) y ()).map bit=_
  rw [show B=_ from rfl,FeistelHybridChallenger.run n hn f (fun i w h => (congrArg List.length (same i w h)).trans (PRF.funWord_length _)),
    out,FeistelHybridExperiment.host]
  exact FeistelNativeGame.observed ..

noncomputable def stage (u s k n : ℕ) (I : Impl PRF.sig) (j : Fin 3) (a : Keys k) (A : Machine 1) (μ : PMF (Table n)) :=
  μ.bind fun g => (uniformOfFintype (Tables n)).bind fun t => observe u k n A (family (fun i => round s k n I (a i)) t j g)

theorem real (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (a : Keys k) (A : Machine 1) :
    let p := params s k n
    (PRF.prfExp p (PRF.realFun p I) (D u s k n I a j A)).map bit =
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
  change ((D u s k n I a j A).runWith (PRF.evalOracle n (PRF.eval _ _ _)) _ ()).map bit=_
  rw [eq]
  exact point u s k n I hn hf j a _ A _

theorem ideal (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (a : Keys k) (A : Machine 1) :
    let p := params s k n
    (PRF.prfExp p (PRF.idealFun p) (D u s k n I a j A)).map bit =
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
    ∃ a : Keys k, let B := D u s k n I a j A
      B.cost≤factor u s k n I a j A*A.cost ∧
      |prob (K.bind fun keys => stage u s k n I j keys A fixed) (·=true)-
        prob (K.bind fun keys => stage u s k n I j keys A (uniformOfFintype (Table n))) (·=true)|≤
      |outputsOne (PRF.prfExp p (PRF.realFun p I) B)-outputsOne (PRF.prfExp p (PRF.idealFun p) B)| := by
  classical
  intro p K fixed
  let X := fun a => stage u s k n I j a A fixed
  let Y := fun a => stage u s k n I j a A (uniformOfFintype (Table n))
  let score := fun a => |prob (X a) (·=true)-prob (Y a) (·=true)|
  obtain ⟨a,_,best⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  refine ⟨a,cost ..,?_⟩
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

end Foundations.FeistelAdaptiveHybrid
