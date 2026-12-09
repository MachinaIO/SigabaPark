import Definitions.Def_Foundations_ThresholdGSSetupPrecision
import Definitions.Def_Foundations_ThresholdGapPKEPort

/-! The ordinary-host reduction receives only a public key. Its setup tape
generates the initial view. The same response tape consumes the runtime share
word on every decryption, including after arbitrarily many intervening calls. -/
set_option maxHeartbeats 1500000
namespace Foundations.ThresholdGSLiveSetup
open SigabaNeo Turing Cslib Probability Cslib.Probability.PMF SigabaNeo.Lattices.Algo
open Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull RSAHashStages RSAHashWires ShamirRoot
open ThresholdGSInternalSetup PrimeShamirTapeSchemes
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
abbrev W := List Bool
abbrev Spec := fun _ : Fin 2 × W => W

def join : Expr := .cat (.reg 0) (.framed (.reg 1))
def args (P w : ℕ) := tuple [.reg 0,.literal (toBits w P),.reg 1,.reg 2,.reg 3]
noncomputable def processor (w b : ℕ) :=
  ShamirRoot.seq (route [ThresholdGSOracleTape.length w,b*m] join)
    (ShamirRoot.seq (route [1,w,w,b*m] (args P w))
      (ThresholdGSFlatSession.stage p L num w b _ (le_refl _)))

theorem process (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (order : ∀ v : H,v^q=1)
    (v : H) (u : Option H) (ys : L → ZMod q) :
    (processor (P:=P) p L num w b).M.run (encodeTuple [ThresholdGSOracleTape.reply H w v u,pack b (ys ∘ num)]) =
      PMF.pure (ThresholdGSVectorGame.serialize H w (fun i => u.map fun z => publicShares p L v z ys i)) := by
  let rs := [encBit u.isSome,ThresholdRSAUnitTape.word w v.val,ThresholdRSAUnitTape.word w (u.getD 1).val]
  let y := pack b (ys ∘ num)
  have rlen := ThresholdGSOracleTape.reply_len H w v u
  change (encodeTuple rs).length=ThresholdGSOracleTape.length w at rlen
  have rt := route_run [ThresholdGSOracleTape.length w,b*m] join [encodeTuple rs,y] (by simp [y,rlen])
  have e : eval id (encodeTuple [encodeTuple rs,y]) [encodeTuple rs,y] join=encodeTuple (rs++[y]) := by
    simp [join,eval,frame_id,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,rs,List.append_assoc]
  rw [e] at rt
  have rt' := route_run [1,w,w,b*m] (args P w) (rs++[y]) (by simp [rs,y,ThresholdRSAUnitTape.word,encBit])
  change (processor (P:=P) p L num w b).M.run (encodeTuple [encodeTuple rs,y])=_
  rw [processor,followed _ _ _ _ rt,followed _ _ _ _ rt']
  simpa [args,rs,y,eval,ThresholdGSFlatSession.ws] using ThresholdGSFlatSession.response H p L num w b _ (le_refl _) hw hn hb order v u ys

noncomputable def send (M : Machine) (shares : W) (z : Fin 2 × W) : ProbOracleComp Spec W := do
  let a ← ProbOracleComp.query (spec:=Spec) z
  if z.1=0 then return a else
    ProbOracleComp.sample (ThresholdGapPKEPort.algorithm M (encodeTuple [a,shares]))

theorem alg (M : Machine) (x : W) : ProbComp.eval (ThresholdGapPKEPort.algorithm M x)=M.run x := rfl

theorem send_law {τ : Type} (w : ℕ) (M : Machine) (shares : W) (render : H → Option H → W)
    (localLaw : ∀ v u,M.run (encodeTuple [ThresholdGSOracleTape.reply H w v u,shares])=PMF.pure (render v u))
    (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H)) (z : Fin 2 × W) (st : τ) :
    ProbOracleComp.runWith (ThresholdGSOracleTape.host H E D (ThresholdGSOracleTape.reply H w))
      (send M shares z) st=ThresholdGSOracleTape.host H E D render z st := by
  rcases z with ⟨i,c⟩
  fin_cases i
  · simp [send,ThresholdGSOracleTape.host]
  · simp only [send,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    change ((D c st).map _).bind _=(D c st).map _
    rw [PMF.bind_map]
    conv_rhs => rw [← PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext z
    rcases z with ⟨⟨v,u⟩,st'⟩
    simp only [Function.comp_apply,show (⟨1,by decide⟩ : Fin 2)≠0 by decide,ite_false,
      ProbOracleComp.runWith_sample,alg,localLaw,PMF.pure_map]

noncomputable def program (w b t : ℕ) (g : (ZMod P)ˣ) (A : Machine 2) (pk : W) : ProbOracleComp Spec W := do
  let x ← ProbOracleComp.sample (ThresholdGapPKEPort.algorithm (machine p L num w b t g) (encodeTuple [pk]))
  ProbOracleComp.simulate (send (processor (P:=P) p L num w b).M ((decodeTuple 3 x).getD 1 [])) (A.machine.runOracle A.time x)

variable {τ : Type}
theorem live (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (g pk : H) (hL : L.card=p.threshold) (a : ZMod q)
    (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H)) (A : Machine 2) (s : τ) :
    CloseTo (ProbOracleComp.runWith (ThresholdGSOracleTape.host H E D (ThresholdGSOracleTape.reply H w))
      (program p L num w b t g.val A (ThresholdRSAUnitTape.word w pk.val)) s)
      ((uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        let ys := fun j : L => Shamir.share p r a j
        A.runWith (ThresholdGSOracleTape.host H E D (fun v u => ThresholdGSVectorGame.serialize H w
          (fun i => u.map fun z => publicShares p L v z ys i))) (initial p L num w b g.val pk.val ys) s)
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  let O := ThresholdGSOracleTape.host H E D (ThresholdGSOracleTape.reply H w)
  let next := fun x : W => ProbOracleComp.runWith O (ProbOracleComp.simulate
    (send (processor (P:=P) p L num w b).M ((decodeTuple 3 x).getD 1 [])) (A.machine.runOracle A.time x)) s
  have h := ThresholdGSSetupPrecision.close p L num w b t hw hn hb g.val pk.val
    (congrArg Subtype.val (order g)) hL a next
  simp only [program,ProbOracleComp.runWith_sample_bind,alg]
  simp only [PMF.bind_map,Function.comp_def] at h
  let target := fun r : Shamir.Randomness p =>
    let ys := fun j : L => Shamir.share p r a j
    A.runWith (ThresholdGSOracleTape.host H E D (fun v u => ThresholdGSVectorGame.serialize H w
      (fun i => u.map fun z => publicShares p L v z ys i))) (initial p L num w b g.val pk.val ys) s
  have same : (fun r => next (initial p L num w b g.val pk.val (fun j => Shamir.share p r a j)))=target := by
    funext r
    let ys := fun j : L => Shamir.share p r a j
    let x := initial p L num w b g.val pk.val ys
    have get : (decodeTuple 3 x).getD 1 []=pack b (ys ∘ num) := by
      unfold x initial
      rw [show 3=[encodeTuple ((List.finRange N).map fun i => ThresholdRSAUnitTape.word w (publicShares p L g.val pk.val ys i)),pack b (ys ∘ num),ThresholdRSAUnitTape.word w pk.val].length from rfl,decodeTuple_encodeTuple];rfl
    change next x=_
    unfold next
    rw [get,ProbOracleComp.runWith_simulate]
    apply congrArg (fun host => ProbOracleComp.runWith host (A.machine.runOracle A.time x) s)
    funext z st
    exact send_law H w _ _ _ (fun v u => process H p L num w b hw hn hb order v u ys) E D z st
  rw [same] at h
  exact h

end Foundations.ThresholdGSLiveSetup
