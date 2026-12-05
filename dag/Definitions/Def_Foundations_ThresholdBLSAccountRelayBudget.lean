import Definitions.Def_Foundations_ThresholdBLSAccountMachine
import Definitions.Def_Foundations_ThresholdBLSPrivateCost
import Definitions.Def_Foundations_ThresholdBLSBudgetRules

/-! Account for both forwarded ports, the extraction exchange, private-view
fetch and installer in the ordinary two-port accountable machine. -/
namespace Foundations.ThresholdBLSAccountRelayBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MerkleBounds CSM MRoutine EtMR NonceRouteWorkspace
open ThresholdBLSAccountPorts ThresholdBLSAccountMachine GGMHM GlueP ElGamalM

private theorem forward (o : Fin 2) (M : Machine) (T L B Y : ℕ)
    (hT : T≤Y) (hL : L≤Y) (hB : B≤Y) (hy : 1≤Y) :
    (ThresholdBLSAccountForward.routine o M T L B).time≤1000000*Y^2 ∧
    Fintype.card (ThresholdBLSAccountForward.routine o M T L B).State≤1000000*Y^2 := by
  let P := SigChallengeIDPublicSign.stage T L
  let F := SigChallengeIDPublicSign.clean
  have lp : P.LoopFree := ⟨lf_frmN ..,DHM.lf_emitW ..⟩
  have lf : F.LoopFree := ⟨trivial,trivial,trivial⟩
  have pc : P.pcount≤100*Y := by simp [P,SigChallengeIDPublicSign.stage,pcount,pcount_frmN,DHM.pcount_emitW,unary];omega
  have fc : F.pcount≤100*Y := by change 3≤_;omega
  have cap : SigChallengeIDPublicSign.budget T L B≤10*Y := by unfold SigChallengeIDPublicSign.budget;omega
  have t (X : Prog 42) (hx : X.LoopFree) (hn : X.pcount≤100*Y) :
      X.timeBoundT (fun _ => SigChallengeIDPublicSign.budget T L B)≤100*Y*(2*(10*Y+100*Y)+5) := by
    apply (timeBoundT_le_pcount X hx _ (fun _ => le_refl _)).trans
    gcongr
  have tp := t P lp pc
  have tf := t F lf fc
  have sp := (DHM.size_le_of_loopFree lp).trans (Nat.mul_le_mul_left 60 pc)
  have sf := (DHM.size_le_of_loopFree lf).trans (Nat.mul_le_mul_left 60 fc)
  have lin := Nat.le_self_pow (by decide : 2≠0) Y
  constructor
  · change takeTime T+(P.timeBoundT _+(queryTime T L+F.timeBoundT _))≤_
    unfold takeTime queryTime;nlinarith
  · rw [ThresholdBLSAccountForward.routine,ThresholdBLSAccountForward.engine,states_fwdF,Nat.card_sum,natCard_takePhase,
      Nat.card_sum,natCard_prog,Nat.card_sum,natCard_queryPhase,natCard_prog]
    change 2*T+10+(P.size+(12+F.size))≤_
    omega

noncomputable def scale (I E : Machine) (T L : ℕ) :=
  let B := limit I E T L
  space I E B+T+L+B+100

theorem cost (I E : Machine) (A : Machine 2) (N L : ℕ) :
    (machine I E A N L).cost≤RedJointCost.factorFor 5 2*(5*scale I E (driver I E A N).time L)^20*(driver I E A N).cost := by
  let D := driver I E A N
  let T := D.time
  let B := limit I E T L
  let Y := scale I E T L
  let V := space I E B
  let M := mc I E B
  let C := carrier (width B)
  have hy : 1≤Y := by dsimp [Y,scale];omega
  have sp : V≤Y := by dsimp [V,Y,B,scale];omega
  have nnB : nn C≤Y := by dsimp [C,Y,scale,space,B];omega
  have tB : T≤Y := by dsimp [Y,scale];omega
  have lB : L≤Y := by dsimp [Y,scale];omega
  have bB : B≤Y := by dsimp [Y,scale,B];omega
  have ic : I.cost≤Y := by dsimp [Y,scale,space];omega
  have hh : (pre B).cost≤Y := by dsimp [Y,B,scale,space];omega
  have tt : (post B E).cost≤Y := by dsimp [Y,B,scale,space];omega
  have h (o : Fin 5) : (ports I E T L o).time≤1000000*Y^2 ∧ Fintype.card (ports I E T L o).State≤1000000*Y^2 := by
    induction o using Fin.addCases (m:=2) (n:=3) with
    | left i => simpa only [ports,Fin.append,Fin.addCases_left] using forward i M T L B Y tB lB bB hy
    | right i =>
      fin_cases i
      · exact RedJointCost.exchange C (1:Fin 2) M _ _ (fitH ..) (fitT ..) T L V Y false hy nnB tB sp hh tt
      · let proj := ThresholdBLSViewPort.program I.time
        have f := ThresholdPaddedPort.resources 2 M T B proj (ThresholdBLSViewPort.flags ..).1
        change (ThresholdPaddedPort.routine 2 M T B proj).time≤_ ∧ Fintype.card (ThresholdPaddedPort.routine 2 M T B proj).State≤_
        have pc : proj.pcount+3≤100*Y := by
          have ti := I.time_le_cost
          simp [proj,ThresholdBLSViewPort.program,ThresholdBLSViewPort.readP,pcount,pcount_rdL,RSATDF.Gen.pcount_moveN']
          omega
        have lin := Nat.le_self_pow (by decide : 2≠0) Y
        constructor
        · apply f.1.trans
          calc takeTime T+(proj.pcount+3)*(2*(B+(proj.pcount+3))+5) ≤
              takeTime T+(100*Y)*(2*(Y+100*Y)+5) := by gcongr
               _ ≤ _ := by unfold takeTime;nlinarith
        · exact f.2.trans (by omega)
      · exact RedJointCost.local_bound C 2 M I (fitI ..) T V Y true hy nnB tB sp ic
  have sm := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).1)
  have cl : clock I E T L≤1000000*(5*Y)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sm
    unfold clock;nlinarith
  have pow : 3^(max I.tapes (max (pre B).tapes (post B E).tapes))≤5*Y := by
    rcases max_choice I.tapes (max (pre B).tapes (post B E).tapes) with e|e
    · rw [e];exact (pow_tapes_le I).trans (by omega)
    · rw [e]
      rcases max_choice (pre B).tapes (post B E).tapes with h|h <;> rw [h] <;> exact (pow_tapes_le _).trans (by omega)
  have fac := RedJointCost.factorFor_le (ports I E T L) (clock I E T L) B (5*Y) (by omega)
    pow (fun o => (h o).2.trans (by gcongr <;> omega)) cl (by omega)
  exact (InlineFwd.cost_fwdMachine_le _ D [] _ _).trans (Nat.mul_le_mul_right _ fac)

open ThresholdBLSBudgetRules ThresholdBLSAccountWires Cascade.PacketRoute Yao.PrepWriter
variable {ι : Type} {z : ι → ℕ}
local macro "arith_cost" : tactic => `(tactic|
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
private theorem message_bound (b : ι → ℕ) (hb : Poly z b) :
    Poly z (fun i => (message (inputCap (b i))).bound) := by
  simp [message,inputCap,Cascade.PacketRoute.route,messageW,Cascade.PacketRoute.field,slice]
  arith_cost
private theorem head_bound (b : ι → ℕ) (hb : Poly z b) : Poly z (fun i => (pre (b i)).cost) := by
  apply actual (s:=fun i => ThresholdBLSAccountFinish.head (inputCap (b i)))
  apply series
  · simp [save,inputCap,Cascade.PacketRoute.route,saveW,Yao.PrepWriter.tuple,Yao.PrepWriter.cat,Yao.PrepWriter.framed,lit,Cascade.PacketRoute.field,slice]
    arith_cost
  · intro x hx
    exact GQExtractCost.carry hx (message_bound b hb)

theorem uniform (I E : ι → Machine) (A : ι → Machine 2) (N L : ι → ℕ)
    (hi : Poly z (fun i => (I i).cost)) (he : Poly z (fun i => (E i).cost))
    (ha : Poly z (fun i => (A i).cost)) (hn : Poly z N) (hl : Poly z L) :
    Poly z (fun i => (machine (I i) (E i) (A i) (N i) (L i)).cost) := by
  let T := fun i => (driver (I i) (E i) (A i) (N i)).time
  let B := fun i => limit (I i) (E i) (T i) (L i)
  have it := ThresholdBLSBudgetRules.time hi
  have et := ThresholdBLSBudgetRules.time he
  have atime := ha.of_le (fun i => (show (A i).time≤(A i).cost by unfold Machine.cost;omega))
  have dcost : Poly z (fun i => (driver (I i) (E i) (A i) (N i)).cost) := by
    apply Poly.of_le _ (fun i => ThresholdBLSAccountDriver.cost (A i) (N i) (I i).time (E i).time)
    arith_cost
  have ht : Poly z T := dcost.of_le (fun i => (show (driver (I i) (E i) (A i) (N i)).time≤(driver (I i) (E i) (A i) (N i)).cost by unfold Machine.cost;omega))
  have hb : Poly z B := ((((it.add et).add ht).add hl).add (MerkleBounds.const 10))
  have hwidth : Poly z (fun i => width (B i)) :=
    (hb.add (ThresholdBLSBudgetRules.time (actual (message_bound B hb)))).add (MerkleBounds.const 1)
  have hc := ((MerkleBounds.const (nn (carrier 0))).add ((MerkleBounds.const 4096).mul hwidth)).of_le
    (fun i => (width_eq (width (B i))).le)
  have ctx : Poly z (fun i => contextCap (B i)) := ((MerkleBounds.const 4).mul hb).add (MerkleBounds.const 2)
  have postCost : Poly z (fun i => (post (B i) (E i)).cost) := GenericThresholdSig.KeyGenTape.seqCost
    (((MerkleBounds.const KM).mul (((MerkleBounds.const 200).mul (ctx.add (MerkleBounds.const 1))).pow 2)).of_le
      (fun i => ThresholdExchangePackets.cost (contextCap (B i)) .reply))
    (GenericThresholdDec.UniformCost.carry he (((MerkleBounds.const 20).mul ctx).add (MerkleBounds.const 10)))
  have sp := (((((MerkleBounds.const 4).mul hc).add (MerkleBounds.const 4)).add hi).add (head_bound B hb)).add postCost
  have sy : Poly z (fun i => scale (I i) (E i) (T i) (L i)) :=
    (((sp.add ht).add hl).add hb).add (MerkleBounds.const 100)
  exact ((((MerkleBounds.const (RedJointCost.factorFor 5 2)).mul (((MerkleBounds.const 5).mul sy).pow 20)).mul dcost)).of_le
    (fun i => cost (I i) (E i) (A i) (N i) (L i))

end Foundations.ThresholdBLSAccountRelayBudget
