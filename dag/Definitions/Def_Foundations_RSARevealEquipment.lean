import Definitions.Def_Foundations_RSARevealRecoveryCost
/-! # Uniform retry, timeout and marked-slot equipment bounds
Rejection sampling is charged once per trial, while re-entrant batching
keeps the cost exponent independent of the number of samples and slots. -/
namespace Foundations.RSARevealEquipment
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSARevealInverterCost RSARevealLayoutCost RSAHashStages RSAHashWires MerkleBounds GGMHM GlueP ElGamalM

theorem retryScan (w T : ℕ) : (RSARevealRetryMachine.scan w T).pcount ≤ (T+1)*(10*(w+1)+10) := by
  induction T with
  | zero => simp [RSARevealRetryMachine.scan,Prog.nop,pcount]
  | succ T ih => simp [RSARevealRetryMachine.scan,pcount,pcount_rdN] at *;nlinarith

theorem retryCost : Q (fun x => (retry x).cost) := by
  have ⟨hw,hk,he,ht,ha⟩:=widths
  have trial : Q (fun x => (RSABlinderTrial.machine (w x) x.rp.e x.b).cost) :=
    ((const _).mul (((hw.add he).add (const 1)).pow 4)).of_le (fun _ => RSABlinderTrial.cost ..)
  have lim:= (trial.of_le (fun x => (RSABlinderTrial.machine (w x) x.rp.e x.b).time_le_cost)).add ((const 4).mul hw)
  have f:=lim.add (const 2)
  have capQ:=ht.mul (((const 2).mul f).add (const 1))
  have cm:=((const KM).mul ((((const 16).mul capQ).add (const 20)).pow 2)).of_le
    (fun x => RevocationTree.Batch.rotate_cost (RevocationTree.Batch.capacity (RSARevealRetryMachine.limit (RSABlinderTrial.machine (w x) x.rp.e x.b) (w x)) (x.T+0)))
  have scan:=((ht.add (const 1)).mul (((const 10).mul (hw.add (const 1))).add (const 10))).of_le
    (fun x =>retryScan (w x) x.T)
  have finish : Q (fun x => (RSARevealRetryMachine.finish (w x) x.T).cost) := by
    apply Poly.of_le _ (fun (x : Arg) => cost_pM_le _ (RSARevealRetryMachine.flags (w x) x.T).1 (x.T*(2*w x+1)))
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have loop := ((const _).mul (((((capQ.add ht).add cm).add finish).add (const 1)).pow 8)).of_le
    (fun x => GGMHM.loopC_le (RevocationTree.Batch.rotate (RevocationTree.Batch.capacity (RSARevealRetryMachine.limit (RSABlinderTrial.machine (w x) x.rp.e x.b) (w x)) (x.T+0)))
      (RSARevealRetryMachine.finish (w x) x.T) _ x.T)
  have bat := (loop.mul (trial.pow 6)).of_le (fun x => RevocationTree.Batch.machine_cost
    (RSABlinderTrial.machine (w x) x.rp.e x.b) (RSARevealRetryMachine.finish (w x) x.T) _ x.T 0)
  have setup : Q (fun x => (RSARevealRetryMachine.setup (w x) x.T).bound) := by
    apply GQCost.wire
    · change Q (fun x => 2*(w x+(w x+0))+2);with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
    · refine Poly.of_le (g:=fun x => x.T*(2*bytes [w x,w x]+1)) ?_ ?_
      · simp [bytes];with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
      · intro x
        exact (tupleSize _ (bytes [w x,w x]) _ _ (by intro e he;obtain ⟨_,rfl⟩:=List.mem_replicate.mp he;rfl)).trans (by simp)
  exact (((const 500000).mul (setup.of_le (fun x => (RSARevealRetryMachine.setup (w x) x.T).cost))).mul bat).of_le
    (fun _ => Machine.cost_andThenLin_le_mul ..)

theorem timeoutScan (w n d : ℕ) : (RSARevealTimeoutDriver.scan w n d).pcount≤
    (d+1)*(10*(w+1)+15)+4*n+20 := by
  induction d with
  | zero => simp [RSARevealTimeoutDriver.scan,pcount,pcount_mvL,pcount_putW];omega
  | succ d ih => simp [RSARevealTimeoutDriver.scan,pcount,pcount_rdN,pcount_putW] at *;nlinarith

theorem timeout : Q (fun x => (RSARevealTimeoutDriver.tag (w x) (k x)).cost) := by
  have ⟨hw,hk,he,ht,ha⟩:=widths
  have sn:=sizeN
  have scan:=((((hk.add (const 1)).mul (((const 10).mul (hw.add (const 1))).add (const 15))).add ((const 4).mul sn)).add (const 20)).of_le
    (fun x => timeoutScan (w x) (N x) (k x))
  apply Poly.of_le _ (fun (x : Arg) => cost_pM_le (RSARevealTimeoutDriver.program (w x) (k x))
    (show (RSARevealTimeoutDriver.program (w x) (k x)).LoopFree from ⟨trivial,lf_rdN ..,lf_rdN ..,(RSARevealTimeoutDriver.shape ..).1⟩) (N x))
  unfold N at scan
  simp only [RSARevealTimeoutDriver.program,pcount,pcount_rdN]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem selectCount (w j : ℕ) (ms : List Bool) : (RSARevealSelected.select w j ms).pcount ≤
    (ms.length+1)*(j+ms.length+40*(w+1)+40) := by
  induction ms generalizing j with
  | nil => simp [RSARevealSelected.select,pcount_putW] <;> omega
  | cons a as ih =>
    have h:=ih (j+1)
    cases a <;> simp [RSARevealSelected.select,pcount,pcount_putW,pcount_frmL,pcount_rdN,unary] at * <;> nlinarith

theorem selected : Q (fun x => (RSARevealSelected.selector (w x) x.ms).cost) := by
  have ⟨hw,hk,he,ht,ha⟩:=widths
  have scan : Q (fun x => (RSARevealSelected.select (w x) 0 x.ms).pcount) := by
    apply Poly.of_le _ (fun (x : Arg) => selectCount (w x) 0 x.ms)
    change Q (fun x => (k x+1)*(0+k x+40*(w x+1)+40));with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have lf (x : Arg) : (RSARevealSelected.prog (w x) (k x) x.ms).LoopFree :=
    ⟨lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,(RSARevealSelected.shape ..).1⟩
  apply Poly.of_le _ (fun (x : Arg) => cost_pM_le _ (lf x) (RSARevealSelected.cap (w x) (k x)))
  simp only [RSARevealSelected.prog,RSARevealSelected.cap,pcount,pcount_rdN];with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem recoverCost : Q (fun x => (recover x).cost) := by
  have hw:=widths.1
  let n:=fun x : Arg => 8*w x+5
  have hn : Q n:=((const 8).mul hw).add (const 5)
  have dr:= (GQCost.wire hn (hn.of_le (fun x => Nat.sub_le (n x) 1))).of_le
    (fun x => (routeN (n x) [] (.drop 1 .input)).cost)
  have good:=(((const 500000).mul dr).mul RSARevealRecoveryCost.recovery).of_le
    (fun x => Machine.cost_andThenLin_le_mul (routeN (n x) [] (.drop 1 .input)).M (RSARevealRecovery.machine x.rp x.bs).M)
  let args:=fun x : Arg => SigmaOrClosedChoice.Input.mk 0 (n x) 1
    ((routeN (n x) [] (.drop 1 .input)).M.andThenLin (RSARevealRecovery.machine x.rp x.bs).M) blank.M
  have asize : Q (fun x => SigmaOrClosedChoice.size (args x)) := ((((const 0).add hn).add (const 1)).add good).add (const blank.M.cost)
  obtain ⟨C,d,h⟩:=SigmaOrClosedChoice.uniform
  have tail:=((const C).mul ((asize.add (const 1)).pow d)).of_le (fun x => h (args x))
  exact (((const 500000).mul selected).mul tail).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)

theorem uniform : ∃ C d : ℕ,∀ (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T : ℕ) (ms : List Bool),
    (RSARevealInverter.inverter A rp bs b T ms).cost≤C*(A.cost+2*rp.primeBits+rp.e.size+ms.length+T+1)^d := by
  have ⟨hw,hk,he,ht,ha⟩:=widths
  have fix : Q fixed := ((((((((((hw.add hk).add he).add retryCost).add recoverCost).add timeout).add inputCost).add preCost).add midCost).add duplicated).add dropped)
  obtain ⟨C,d,h⟩:=RSARevealInverterCost.complete
  obtain ⟨C',d',lim⟩:=((const C).mul (((ha.add fix).add (const 1)).pow d))
  exact ⟨C',d',fun A rp bs b T ms => (h ⟨A,rp,bs,b,T,ms⟩).trans (lim ⟨A,rp,bs,b,T,ms⟩)⟩
end Foundations.RSARevealEquipment
