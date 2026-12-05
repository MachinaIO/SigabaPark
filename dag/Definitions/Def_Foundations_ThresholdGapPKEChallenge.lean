import Definitions.Def_Foundations_ThresholdGapPKEPort

/-! A single ordinary PKE encryption query embeds an actual component of
the generic threshold ciphertext. Sharing and all other recipient
encryptions run locally with independent tapes. -/
namespace Foundations.ThresholdGapPKEChallenge
open SigabaNeo Cslib Threshold
open GenericThresholdDec (words sp)
open ThresholdGapPKEPort GenericThresholdDecC GenericThresholdDecC.Adaptive

noncomputable def first {Alg : Type} {sig : Alg → AlgSig} (I : Impl sig) (o : Alg) (pw : Word) (xs : List Word) :=
  (fun raw => (decodeTuple (sig o).outputs.length raw).getD 0 []) <$>
    algorithm (I.machine o) (encodeTuple (pw::xs))

theorem first_law {Alg : Type} {sig : Alg → AlgSig} (I : Impl sig) (o : Alg) (pw : Word) (xs : List Word) :
    ProbComp.eval (first I o pw xs)=out1 I o pw xs := by
  simp only [first,ProbComp.eval_map,out1,Impl.run,PMF.map_comp];rfl

def samples : List (ProbComp Word) → ProbComp (List Word)
  | [] => pure []
  | μ::xs => do let a ← μ; List.cons a <$> samples xs

theorem samples_law (ms : List (ProbComp Word)) : ProbComp.eval (samples ms)=seqPMF (ms.map ProbComp.eval) := by
  induction ms with
  | nil => simp [samples,seqPMF,ProbComp.eval_pure]
  | cons m ms ih => simp [samples,seqPMF,ProbComp.eval_bind,ProbComp.eval_map,ih]

noncomputable def batchDraw (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (k : ℕ)
    (j : Fin p.n) (L : Finset ℕ) (pk d w star : Word) :=
  samples ((List.finRange p.n).map (fun i => if i=j then pure star else
    first E PKE.Alg.enc (PKE.paramsWord b) [share p.n pk (i+1),
      encodeTuple [d,Hybrid.component k j L (i+1) (share p.n w (i+1))]]))

theorem batch_law (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (k : ℕ)
    (j : Fin p.n) (L : Finset ℕ) (pk d w star : Word) :
    ProbComp.eval (batchDraw p b E k j L pk d w star)=
      ThresholdOracleBatch.batch (List.finRange p.n) j (PMF.pure star) (locals p b E j k L pk d w) := by
  rw [batchDraw,samples_law,ThresholdOracleBatch.batch,List.map_map]
  apply congrArg seqPMF
  apply List.map_congr_left
  intro i _
  by_cases eq : i=j <;> simp [eq,Function.comp_def,first_law,ProbComp.eval_pure,locals,PKE.enc]

noncomputable def challenge (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word) :
    ProbOracleComp Base (Word × Hybrid.ChallengeLog) := do
  let w ← ProbOracleComp.sample (first S SecretSharing.Alg.share (SecretSharing.paramsWord words (sp p)) [m])
  let star ← ProbOracleComp.query (spec:=Base) (PKE.encOp,encodeTuple [encodeTuple [d,share p.n w (j+1)],
    encodeTuple [d,Hybrid.fill k]])
  let cs ← ProbOracleComp.sample (batchDraw p b E k j L pk d w star)
  return (encodeTuple cs,[(cs.getD j [],d)])

theorem challenge_run (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word) (O : Host (List Word)) :
    ProbOracleComp.runWith O (challenge p b S E k j L pk m d) [] =
      (encrypt p b S E k j L pk m d O [] []).map (fun r => ((r.1,r.2.1),r.2.2)) := by
  simp only [challenge,ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure,ProbOracleComp.runWith_sample,first_law,batch_law,encrypt,ThresholdOracleBatch.exchange,
    PMF.map_bind,PMF.bind_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,List.nil_append]
  rfl

end Foundations.ThresholdGapPKEChallenge
