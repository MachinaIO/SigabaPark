import Definitions.Def_Foundations_ThresholdBLSPrivateMachine
import Definitions.Def_Foundations_ThresholdGSPrivateCost

/-! Uniform clock and description overhead of the adaptive relay with private view projection. -/
namespace Foundations.ThresholdBLSPrivateCost
open SigabaNeo SigabaNeo.Tape.Prog MerkleBounds CSM MRoutine EtMR NonceRouteWorkspace
open ThresholdGSPrivatePorts (W Procs cap space mc headM fitH fitT fitI)
open ThresholdGSPrivateCost (scale head_cost)
open ThresholdBLSPrivatePorts ThresholdBLSPrivateMachine GGMHM GlueP ElGamalM

theorem cost (I : Machine) (P : Procs) (A : Machine 2) (N L : ℕ) :
    (machine I P A N L).cost≤RedJointCost.factorFor 4 2*(4*scale I P (driver I A N).time L)^20*(driver I A N).cost := by
  let D := driver I A N
  let T := D.time
  let B := cap I P T L
  let Y := scale I P T L
  let V := space I P B
  let M := mc I P B
  let C := carrier B
  have hy : 1≤Y := by dsimp [Y,scale];omega
  have sp : V≤Y := by dsimp [V,Y,B,scale];omega
  have nnB : nn C≤Y := by dsimp [C,Y,scale,space,B];omega
  have tB : T≤Y := by dsimp [Y,scale];omega
  have bB : B≤Y := by dsimp [Y,scale,B];omega
  have ic : I.cost≤Y := by dsimp [Y,scale,space];omega
  have hh : (headM B).cost≤Y := by dsimp [Y,B,scale,space];omega
  have tt (o : Fin 2) : (ThresholdGSFlatRelay.tailM B (P o)).cost≤Y := by fin_cases o <;> dsimp [Y,B,scale,space] <;> omega
  have h (o : Fin 4) : (ports I P T L o).time≤1000000*Y^2 ∧ Fintype.card (ports I P T L o).State≤1000000*Y^2 := by
    induction o using Fin.addCases (m:=2) (n:=2) with
    | left i => simpa only [ports,ThresholdGSPrivatePorts.ports,Fin.append,Fin.addCases_left] using RedJointCost.exchange C i M _ _ (fitH ..) (fitT ..) T L V Y false hy nnB tB sp hh (tt i)
    | right i =>
      fin_cases i
      · let proj := ThresholdBLSViewPort.program I.time
        have f := ThresholdPaddedPort.resources 2 M T B proj (ThresholdBLSViewPort.flags ..).1
        change (ThresholdPaddedPort.routine 2 M T B proj).time≤_ ∧ Fintype.card (ThresholdPaddedPort.routine 2 M T B proj).State≤_
        have pc : proj.pcount+3≤100*Y := by
          have ti := I.time_le_cost
          simp [proj,ThresholdBLSViewPort.program,ThresholdBLSViewPort.readP,pcount,pcount_rdL,
            RSATDF.Gen.pcount_moveN']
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
  have cl : clock I P T L≤1000000*(4*Y)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sm
    unfold clock;nlinarith
  have pow : 3^ThresholdGSPrivatePorts.tapes I P B≤4*Y := by
    unfold ThresholdGSPrivatePorts.tapes
    rcases max_choice I.tapes (max (headM B).tapes (max (ThresholdGSFlatRelay.tailM B (P 0)).tapes (ThresholdGSFlatRelay.tailM B (P 1)).tapes)) with h|h
    · rw [h];exact (pow_tapes_le I).trans (by omega)
    · rw [h]
      rcases max_choice (headM B).tapes (max (ThresholdGSFlatRelay.tailM B (P 0)).tapes (ThresholdGSFlatRelay.tailM B (P 1)).tapes) with e|e
      · rw [e];exact (pow_tapes_le _).trans (by omega)
      · rw [e]
        rcases max_choice (ThresholdGSFlatRelay.tailM B (P 0)).tapes (ThresholdGSFlatRelay.tailM B (P 1)).tapes with v|v <;>
          rw [v] <;> exact (pow_tapes_le _).trans (by have := tt 0;have := tt 1;omega)
  have fac := RedJointCost.factorFor_le (ports I P T L) (clock I P T L) B (4*Y) (by omega)
    pow (fun o => (h o).2.trans (by gcongr <;> omega)) cl (by omega)
  exact (InlineFwd.cost_fwdMachine_le _ D [] _ _).trans (Nat.mul_le_mul_right _ fac)

structure Inputs where
  I : Machine
  P : Procs
  A : Machine 2
  N : ℕ
  L : ℕ
def size (i : Inputs) := i.I.cost+(i.P 0).cost+(i.P 1).cost+i.A.cost+i.N+i.L
theorem uniform : ∃ K d : ℕ,∀ i : Inputs,(machine i.I i.P i.A i.N i.L).cost≤K*(size i+1)^d := by
  change Poly size _
  have iC : Poly size (fun i => i.I.cost) := linear (by intro i;unfold size;omega)
  have p0 : Poly size (fun i => (i.P 0).cost) := linear (by intro i;unfold size;omega)
  have p1 : Poly size (fun i => (i.P 1).cost) := linear (by intro i;unfold size;omega)
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have l : Poly size Inputs.L := linear (by intro i;unfold size;omega)
  have n : Poly size Inputs.N := linear (by intro i;unfold size;omega)
  let T := fun i : Inputs => (driver i.I i.A i.N).time
  let B := fun i : Inputs => cap i.I i.P (T i) i.L
  have it := iC.of_le (fun i => i.I.time_le_cost)
  have da : Poly size (fun i => (driver i.I i.A i.N).cost) := by
    have m : Poly size (fun i => ThresholdAdaptiveCost.driverBound i.N i.I.time) := by
      unfold ThresholdAdaptiveCost.driverBound
      with_reducible repeat' first | assumption | apply Poly.add | apply Poly.mul | exact MerkleBounds.const _
    exact (m.mul a).of_le (fun i => ThresholdAdaptiveCost.driver_cost i.A i.N i.I.time)
  have t : Poly size T := da.of_le (fun i => (show (driver i.I i.A i.N).time≤(driver i.I i.A i.N).cost by unfold Machine.cost;omega))
  have pt0 := p0.of_le (fun i => (i.P 0).time_le_cost)
  have pt1 := p1.of_le (fun i => (i.P 1).time_le_cost)
  have b : Poly size B := (((((it.add t).add l).add pt0).add pt1).add (const 10))
  have hd := ((const KM).mul (((const 200).mul (b.add (const 1))).pow 2)).of_le (fun i => head_cost (B i))
  have tl (o : Fin 2) (hp : Poly size (fun i => (i.P o).cost)) := GenericThresholdSig.KeyGenTape.seqCost
    (((const KM).mul (((const 200).mul (b.add (const 1))).pow 2)).of_le (fun i => ThresholdExchangePackets.cost (B i) .reply))
    (GenericThresholdDec.UniformCost.carry hp (((const 20).mul b).add (const 10)))
  have cn := ((const (nn (carrier 0))).add ((const 4096).mul b)).of_le (fun i => (width_eq (B i)).le)
  have sp := ((((((const 4).mul cn).add (const 4)).add iC).add hd).add (tl 0 p0)).add (tl 1 p1)
  have y : Poly size (fun i => scale i.I i.P (T i) i.L) := (((sp.add t).add l).add b).add (const 100)
  exact (((const (RedJointCost.factorFor 4 2)).mul (((const 4).mul y).pow 20)).mul da).of_le (fun i => cost i.I i.P i.A i.N i.L)
end Foundations.ThresholdBLSPrivateCost
