import Definitions.Def_Foundations_FeistelSingleChallenger
import Definitions.Def_Foundations_ANSIRawMachine

namespace Foundations.FeistelFixedHybrid
open SigabaNeo Cslib Crypto.LubyRackoff FeistelThreeGame
open FeistelHybridRounds (W)
open FeistelHybridExperiment (lift)
open FeistelNativeGame (bit)
abbrev Tables := FeistelHybridSecurity.Tables

theorem agree (n : ℕ) (f g : Fin 3 → W → W) (h : ∀ i (w : W),w.length=n → f i w=g i w) (q : W) :
    FeistelHybridDriver.output n f q=FeistelHybridDriver.output n g q := by
  unfold FeistelHybridDriver.output
  split
  next hx =>
    have hl : (q.take n).length=n := by simp [hx]
    have hr : (q.drop n).length=n := by simp [hx]
    simp only [FeistelHybridRounds.next]
    rw [h 0 _ hr,h 1 _ (by simp [hl]),h 2 _ (by simp [hr])]
  next => rfl

noncomputable def machine (u k n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 1) :=
  (FeistelSingleChallenger.machine n F j (FeistelHybridChallenger.machine n A)).fixInput (BlockCipher.paramsWord (bcParams u k n))

noncomputable def factor (u k n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 1) :=
  fixFactor (BlockCipher.paramsWord (bcParams u k n)).length *
    (FeistelSingleChallenger.factor (FeistelHybridChallenger.machine n A).time n F j * FeistelHybridChallenger.factor n)

theorem cost (u k n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 1) :
    (machine u k n F j A).cost≤factor u k n F j A*A.cost := by
  unfold factor
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact (Machine.cost_fixInput_le ..).trans (Nat.mul_le_mul_left _
    ((FeistelSingleChallenger.cost ..).trans (Nat.mul_le_mul_left _ (FeistelHybridChallenger.cost ..))))

theorem observed (u k n : ℕ) (hn : 0<n) (F : Fin 3 → Machine) (j : Fin 3)
    (ht : ∀ i,(F i).Deterministic) (T : Tables n)
    (hw : ∀ i,i≠j → ∀ x : BitString n,(F i).run (PRF.funWord x)=PMF.pure (PRF.funWord (T i x)))
    (A : Machine 1) (x : W) :
    ((machine u k n F j A).runWith (PRF.evalOracle n (fun w => PMF.pure (lift T j w))) x ()).map bit =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun p => PMF.pure (feistel3 (T 0) (T 1) (T 2) p)) (observer u k n A) := by
  let O := PRF.evalOracle n (fun w => PMF.pure (lift T j w))
  have hr (q : W) (s : Unit) z (hz : z∈(O (0,q) s).support) : z.1.length≤n := by
    by_cases h : q.length=n <;> simp [O,PRF.evalOracle,h,PMF.mem_support_pure_iff] at hz <;> subst z <;> simp [lift,PRF.funWord_length]
  choose fs hs using fun i q => ElGamalM.run_pure_of_det (F i) (ht i) q
  let f := fun (i : Fin 3) (q : W) => if i=j then (if q.length=n then lift T j q else []) else fs i q
  have hem : FeistelSingleChallenger.mixed F j O=FeistelHybridRounds.oracle f := by
    funext q st
    by_cases e : q.1=j <;> by_cases h : q.2.length=n <;>
      simp [FeistelSingleChallenger.mixed,e,h,FeistelHybridRounds.oracle,O,PRF.evalOracle,f,hs]
  have same (i : Fin 3) (w : W) (l : w.length=n) : f i w=lift T i w := by
    by_cases e : i=j
    · subst i;simp [f,l]
    · have eq : PRF.funWord (PRF.wordFun n w)=w := l ▸ PRF.funWord_wordFun _
      have h := hw i e (PRF.wordFun n w)
      rw [eq,hs] at h
      have mem : fs i w ∈ (PMF.pure (PRF.funWord (T i (PRF.wordFun n w)))).support := by rw [←h];simp
      simpa [f,e,lift] using (PMF.mem_support_pure_iff ..).mp mem
  have out : FeistelHybridChallenger.outer n f=FeistelHybridChallenger.outer n (lift T) := by
    funext q s;unfold FeistelHybridChallenger.outer;rw [agree n f (lift T) same]
  rw [machine,Machine.runWith_fixInput,FeistelSingleChallenger.run n F j _ O hr,hem,
    FeistelHybridChallenger.run n hn f (fun i w h => (congrArg List.length (same i w h)).trans (PRF.funWord_length _)) ,
    out,FeistelHybridExperiment.host]
  exact FeistelNativeGame.observed ..

noncomputable def evaluator (s k n : ℕ) (I : Impl PRF.sig) (a : BitString k) :=
  (ANSIRawMachine.inputM (PRF.paramsWord (params s k n)) (PRF.funWord a) n).andThenLin (PRFOutputBlocks.Generator.evaluator I)

theorem keyed (s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I) (a : BitString k) :
    (evaluator s k n I a).Deterministic ∧ ∀ x : BitString n,
    (evaluator s k n I a).run (PRF.funWord x)=PMF.pure (PRF.funWord (round s k n I a x)) := by
  constructor
  · apply Carry.deterministic_andThenLin
    · exact GlueP.deterministic_boundedM _ (ANSIRawMachine.flags ..).2 _
    · have detP (P : SigabaNeo.Tape.Prog 42) (hc : P.CoinFree) (m : ℕ) : (GGMHM.pM P m).Deterministic :=
        Kit.deterministic_machineC (.prog P) hc _ _ _
      exact Carry.deterministic_andThenLin _ _ (I.deterministic _ rfl) (detP _ (ElGamalM.cf_dec1P ..) _)
  · intro x
    rw [evaluator,Machine.run_andThenLin,ANSIRawMachine.input_law _ _ _ _ (PRF.funWord_length x).le,PMF.pure_bind]
    exact (PRFOutputBlocks.Generator.evaluator_run (params s k n) I _ _).trans (round_run _ _ _ _ hf a x)

end Foundations.FeistelFixedHybrid
