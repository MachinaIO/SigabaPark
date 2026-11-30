import Definitions.Def_Foundations_SaltCollisionDriver
import Definitions.Def_Foundations_EnhancedSaltNative

/-! # Honest transcript of the tape collision simulator

At a fixed legal query the challenger supplies the salt. At every other query
the simulator signs using its private salt. The same transcript identifies
the external challenge row for both the ordinary and enhanced hash games. -/
namespace Foundations.SaltCollisionTranscript
open SigabaNeo Cslib Cslib.Probability.PMF SaltCollisionDriver SaltedTargetRelay
open SaltedSignatureTape (payload)
open SaltCollisionPorts (answer plan)
open SaltedNativeBridge (signer signerLaw)

def label (j : ℕ) (l : Log) := (schedule j l.length,l[j]?)
noncomputable def sign (g : Setup) (H : W → W → W) (r m : W) :=
  signer g.b g.s g.sk (payload g.mode r (H r m))
def Evaluates (g : Setup) (H : W → W → W) :=
  ∀ r m : W,r.length=g.p.keyLen → TCRHash.IsMsg g.p m → g.D.run (encodeTuple [m,r])=PMF.pure (H r m)

theorem one (g : Setup) (H : W → W → W) (eval : Evaluates g H) (r m : W)
    (hr : r.length=g.p.keyLen) (hm : TCRHash.IsMsg g.p m) :
    g.signer.run (encodeTuple [m,r,g.sk]) = ((sign g H r m).eval).map fun v => encodeTuple [v,r] := by
  have hmax := EtMR.le_maxL g.p.msgLens hm
  simp only [sign,signerLaw]
  rw [g.signer_eq]
  apply SaltedChosenSigner.law <;> first | exact eval r m hr hm | simp [Setup.size,Inputs.size,SaltedCommitTape.dummy] at * <;> omega

theorem reply (g : Setup) (H : W → W → W) (eval : Evaluates g H) (m st a : W)
    (hm : TCRHash.IsMsg g.p m) (ha : st.headD false=true → a.length=g.p.keyLen) :
    receive g st m a =
      (uniformWord g.p.keyLen).bind fun r =>
        let k := if st.headD false then a else r
        ((sign g H k m).eval).map fun v => (encodeTuple [v,k],st.tail) := by
  have cut (h : st.headD false=true) : a.take g.p.keyLen=a := List.take_of_length_le (ha h).le
  unfold receive SaltCollisionPorts.batch
  apply bind_congr_on_support
  intro r hr
  have hl := BitString.length_of_mem_support_uniformList hr
  cases e : st.headD false
  · simp only [take,flag,next,hm,decide_true,Bool.true_and,e,EtMM.hd_flagW,Bool.false_eq_true,ite_false,ite_true]
    rw [show g.signer.run _ = _ from one g H eval r m hl hm,PMF.map_comp];rfl
  · simp only [take,flag,next,hm,decide_true,Bool.true_and,e,EtMM.hd_flagW,ite_false,ite_true,cut e]
    rw [show g.signer.run _ = _ from one g H eval a m (ha e) hm,PMF.map_comp];rfl

theorem invalid (g : Setup) (m st a : W) (hm : ¬ TCRHash.IsMsg g.p m) :
    receive g st m a=PMF.pure ([],st) := by
  simp [receive,SaltCollisionPorts.batch,take,next,flag,hm,EtMM.hd_flagW,← PMF.bind_pure_comp,Function.comp_def,PMF.bind_const]

theorem step (g : Setup) (H : W → W → W) (eval : Evaluates g H) (j : ℕ)
    (q : Fin 1 × W) (l : Log) :
    (honest g.p (sign g H) q l).map (fun z => (z.1,label j z.2)) =
      joint g (TCRHash.tcrOracle g.p) q (label j l) := by
  obtain ⟨head,tail⟩ := scheduled j l.length
  have nxt (m r : W) : schedule j (l++[(m,r)]).length=(schedule j l.length).tail := by simp [tail]
  by_cases good : TCRHash.IsMsg g.p q.2
  · by_cases eq : j=l.length
    · have sel : (schedule j l.length).headD false=true := by rw [head];simp [eq]
      have ext : TCRHash.tcrOracle g.p (0,(plan g.p (schedule j l.length) q.2).1) l[j]? =
          (uniformWord g.p.keyLen).map (fun r => (r,some (q.2,r))) := by
        simp only [plan,good,decide_true,Bool.true_and,sel,ite_true];rw [List.getElem?_eq_none (by omega)];simp [TCRHash.tcrOracle,good]
      unfold joint jointOf
      simp only [label,Prod.fst,Prod.snd]
      rw [ext,PMF.bind_map]
      simp only [honest,good,ite_true,PMF.map_bind]
      apply bind_congr_on_support;intro r hr
      have hl := BitString.length_of_mem_support_uniformList hr
      simp only [Function.comp_apply]
      rw [show receive g _ q.2 r = _ from reply g H eval q.2 _ r good (fun _ => hl)]
      simp only [sel,ite_true,PMF.bind_const,PMF.map_comp,Function.comp_def,label]
      rw [show (l++[(q.2,r)])[j]?=some (q.2,r) by rw [eq,List.getElem?_concat_length]]
      simp only [nxt]
    · have nosel : (schedule j l.length).headD false=false := by rw [head];simp [eq]
      have keep (m r : W) : (l++[(m,r)])[j]?=l[j]? := by
        by_cases small : j<l.length
        · exact List.getElem?_append_left small
        · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
      unfold joint jointOf
      simp only [label,Prod.fst,Prod.snd]
      rw [show (plan g.p (schedule j l.length) q.2).1=SaltedCommitTape.dummy g.p from by simp only [plan,good,decide_true,Bool.true_and,nosel,Bool.false_eq_true,ite_false],
        SaltedWireStep.dummyReply,PMF.pure_bind]
      rw [show receive g _ q.2 [] = _ from reply g H eval q.2 _ [] good (by rw [nosel];simp)]
      simp only [honest,good,ite_true,PMF.map_bind,PMF.map_comp,Function.comp_def,label,nosel,nxt,keep,Bool.false_eq_true,ite_false]
  · unfold joint jointOf
    simp only [label,Prod.fst,Prod.snd]
    rw [show (plan g.p (schedule j l.length) q.2).1=SaltedCommitTape.dummy g.p from by simp [plan,good],
      SaltedWireStep.dummyReply,PMF.pure_bind]
    simp [invalid g q.2 _ _ good,honest,good,label]

theorem run (g : Setup) (H : W → W → W) (eval : Evaluates g H) (A : Machine 1) (j : ℕ)
    (ht : A.time≤g.T) (hj : j<g.slots) (x : W) :
    (machine g A j).runWith (TCRHash.tcrOracle g.p) x none =
      (A.runWith (honest g.p (sign g H)) x []).map (fun z => (z.1,z.2[j]?)) := by
  have proj := ProbOracleComp.runWith_map_state (honest g.p (sign g H)) (joint g (TCRHash.tcrOracle g.p))
    (label j) (step g H eval j) (A.machine.runOracle A.time x) []
  rw [SaltCollisionDriver.run g _ A j ht hj]
  change _ = A.runWith _ x (label j []) at proj
  rw [show (schedule j 0,none)=label j [] by simp [label],← proj,PMF.map_comp]
  rfl

end Foundations.SaltCollisionTranscript
