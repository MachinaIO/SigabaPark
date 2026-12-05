import Definitions.Def_Foundations_BLSClosedSingle
import Definitions.Def_Foundations_BLSRouteCost
import Definitions.Def_Foundations_BLSTableReplyCost

/-! # Cost of the ordinary BLS machine in terms of native arithmetic and recognition -/
namespace Foundations.BLSNativeCost
open SigabaNeo Cslib ROM Pairing BLSRecognition BLSClosedSingle BLSSingleCapacity
open ShamirRoot MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter BLSRouteCost

structure Args where
  p : Certified.Params
  accepted : ROM.Word → Prop
  reader : Recognizer accepted
  Q : ℕ
  t : ℕ
  L : ℕ
  A : Machine 2

def W (i : Args) := width i.L i.A
def B (i : Args) := packet i.p i.Q (W i) i.A.time (V i.A)

noncomputable def size (i : Args) := i.A.cost+i.reader.machine.cost+i.Q+i.t+i.L+
  i.p.val.curve.width+BLSEntryMachine.widthOf (i.Q+1)+BLSEntryMachine.widthOf i.p.val.q+
  (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound+(BLSFinalCurve.stage i.p).bound
abbrev P := Poly size
theorem clk : P (fun i => i.A.time) := (linear (f:= fun i : Args => i.A.cost)
  (by intro i;unfold size;omega)).of_le fun i => Nat.le_add_right .. 
theorem bits : P (fun i => i.p.val.curve.width) := linear (by intro i;unfold size;omega)
theorem pointSize : P (fun i => CurvePoint.size i.p.val.curve) := by
  unfold CurvePoint.size
  exact ((const 2).mul bits).add (const 1)
theorem wide : P W := (linear (f:=Args.L) (by intro i;unfold size;omega)).add (clk.add (const 1))
theorem quota : P Args.Q := linear (by intro i;unfold size;omega)
theorem scalarWidth : P (fun i => BLSEntryMachine.widthOf i.p.val.q) := linear (by intro i;unfold size;omega)
theorem rCost : P (fun i => i.reader.machine.cost) := linear (by intro i;unfold size;omega)

def lookupArgs (i : Args) : BLSLookupCost.Args := ⟨i.p,i.Q,i.t,W i,i.A.time⟩
theorem querySize : P (fun i => BLSLookupCost.size (lookupArgs i)) :=
  ((((linear (f:=fun i : Args => BLSEntryMachine.widthOf (i.Q+1)) (by intro i;unfold size;omega)).add scalarWidth).add
    (linear (f:=Args.t) (by intro i;unfold size;omega))).add wide).add clk

theorem rebase {α : Type} {s f : α → ℕ} (j : Args → α) (h : Poly s f) (hj : P (fun i => s (j i))) :
    P (fun i => f (j i)) := by
  obtain ⟨K,d,h⟩ := h
  exact ((const K).mul ((hj.add (const 1)).pow d)).of_le fun i => h (j i)

theorem capBound : P (fun i => cap i.p i.Q (W i) i.A.time) := by
  have hc := clk
  have hw := wide
  have hq := quota
  have hs := scalarWidth
  have hp := bits
  simp only [cap,BLSSingleCapacity.inner,k,n,BLSRecognizedLookup.entryBound]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem packetBound : P B := (const 2).mul ((clk.add (const 1)).add capBound) |>.add (const 2)

section
open BLSTableReplyCost
theorem tableStage : Poly BLSTableReplyCost.size (fun i => (BLSTableReply.stage i.p i.hash i.Q i.t i.L i.N i.B).bound) := by
  have hb : BLSTableReplyCost.P BLSTableReplyCost.Args.B := linear (by intro i; unfold BLSTableReplyCost.size;omega)
  let read := fun i : BLSTableReplyCost.Args => first i.B (BLSRecognizedLookup.lookup i.p i.Q i.t i.L i.N)
  have rd : BLSTableReplyCost.P (fun i => (read i).bound) := first_bound hb lookup
  let unpack := fun i : BLSTableReplyCost.Args => BLSPrivateLookup.unpack (read i).bound
  have un : BLSTableReplyCost.P (fun i => (unpack i).bound) := by
    simp only [unpack,BLSPrivateLookup.unpack,route,BLSPrivateLookup.flatten,tuple,cat,lit,framed,field,slice,
      List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  let prep := fun i : BLSTableReplyCost.Args => route (unpack i).bound [1,2,3,4,5] (BLSTableReply.assemble (unpack i).bound)
  have hp : BLSTableReplyCost.P (fun i => (prep i).bound) := by
    simp only [prep,route,BLSTableReply.assemble,tuple,cat,lit,framed,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have allStages : BLSTableReplyCost.P (fun i => (BLSTableReply.stage i.p i.hash i.Q i.t i.L i.N i.B).bound) :=
    GQCost.sqStage rd (GQCost.sqStage un (GQCost.sqStage hp (first_bound hp (source hp))))
  exact allStages
end

theorem reply (flag : Bool) :
    Controlled size (fun i b => BLSTableReply.stage i.p flag i.Q i.t (W i) i.A.time b) := by
  intro b hb
  let j (i : Args) : BLSTableReplyCost.Args := ⟨lookupArgs i,flag,b i⟩
  have curve : P (fun i => (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound) :=
    linear (by intro i;unfold size;omega)
  have hj : P (fun i => BLSTableReplyCost.size (j i)) := ((querySize.add hb).add pointSize).add curve
  exact rebase (s:=BLSTableReplyCost.size) (f:=fun i => (BLSTableReply.stage i.p i.hash i.Q i.t i.L i.N i.B).bound) j tableStage hj

noncomputable def service (i : Args) (flag : Bool) (b : ℕ) :=
  chain (BLSQuotaPorts.openState b) fun c => chain (BLSQuotaPorts.gate c) fun d =>
    BLSAdmission.stage i.reader d (BLSQuotaMachine.authorized i.p flag i.Q i.t (W i) i.A.time d)

theorem serviceBound (flag : Bool) : Controlled size (fun i b => service i flag b) :=
  chainP openState (chainP gate (admission Args.reader rCost
    (chainP prepare (chainP (firstP (reply flag)) (chainP openReply (saveReply flag))))))

theorem costOf {m : Args → Stage} (hm : P (fun i => (m i).bound)) :
    P (fun i => (m i).M.cost) := hm.of_le fun i => (m i).cost

theorem wrapped (flag : Bool) :
    P (fun i => (BLSFuelMachine.wrap (B i) (service i flag (B i)).M).M.cost) :=
  costOf (wrap (costOf (serviceBound flag B packetBound)) B packetBound)

theorem norm : Controlled size (fun i b => BLSNormalize.evaluate i.p b) := by
  intro b hb
  have w := bits
  have digit {off : Args → ℕ} (h : P off) : P (fun i => (BLSNormalize.digits 3 (off i) i.p.val.curve.width).bound) :=
    ((const 1).add (w.mul ((h.add w).add (const 10)))).of_le fun i => BLSNormalize.digits_bound ..
  have d₁ := digit (const 1)
  have d₂ := digit ((const 1).add w)
  apply GQCost.sqStage _ (linear (by intro i;unfold size;omega) : P (fun i => (BLSFinalCurve.stage i.p).bound))
  simp only [BLSNormalize.prepare,BLSNormalize.writer,route,tuple,framed,cat,lit,test,field,slice,List.length_cons,List.length_nil,List.length_replicate]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem unpack : Controlled size (fun _ b => BLSPrivateLookup.unpack b) := by
  intro b hb
  simp only [BLSPrivateLookup.unpack,route,BLSPrivateLookup.flatten,tuple,framed,cat,lit,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem extract : Controlled size (fun i b => BLSTerminalMachine.extract i.p i.Q i.t (W i) i.A.time b) :=
  chainP (firstP (fun _ _ => rebase (s:=BLSLookupCost.size) (f:=fun i => (BLSRecognizedLookup.lookup i.p i.Q i.t i.L i.N).bound) lookupArgs BLSLookupCost.lookup_cost querySize))
    (chainP unpack (chainP scalarInput norm))

noncomputable def terminal (i : Args) (b : ℕ) :=
  chain (BLSTerminalPorts.pairGate b) fun c => BLSAdmission.stage (BLSPairFormat.recognizer b) c
    (chain (BLSTerminalPorts.messageGate c) fun d => BLSAdmission.stage i.reader d
      (BLSTerminalMachine.extract i.p i.Q i.t (W i) i.A.time d))

theorem terminalBound : Controlled size terminal := by
  intro b hb
  have hr : P (fun i => (BLSPairFormat.recognizer (b i)).machine.cost) :=
    ((const _).mul ((((const 30).mul hb).add (const 50)).pow 2)).of_le fun i => BLSPairFormat.cost _
  exact GQCost.sqStage (pairGate b hb)
    (admission (fun i => BLSPairFormat.recognizer (b i)) hr (chainP messageGate (admission Args.reader rCost extract))
      _ (pairGate b hb))

theorem keyWidth : P (fun i => k i.p) := ((const 4).mul bits).add (const 1)
theorem baseWidth : P (fun i => n i.p) := ((const 2).mul bits).add (const 1)

noncomputable def install (i : Args) := BLSChallengeInstall.machine (n i.p) (k i.p) i.Q
theorem installCost : P (fun i => (install i).cost) := by
  obtain ⟨K,h⟩ := BLSChallengeInstall.cost
  exact ((const K).mul ((((baseWidth.add keyWidth).add quota).add (const 1)).pow 2)).of_le fun i => h ..

theorem setupCost : P (fun i => (BLSAccess.setup i.A.time (install i)).cost) := by
  have ht := installCost.of_le (fun i => (install i).time_le_cost)
  let wr := fun i : Args => BLSAccess.wrapWriter i.A.time (install i).time
  have hw : P (fun i => (wr i).bound) := by
    have hg := clk
    simp only [wr,BLSAccess.wrapWriter,tuple,cat,framed,lit,slice,List.length_replicate,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have hc := ((const (2^0+1)).mul hw).of_le (fun i => (wr i).count 0)
  have hp := ((const (GGMHM.KM+6*3^42*65*241)).mul (((ht.add hc).add (const 2)).pow 2)).of_le
    (fun i => GlueP.cost_boundedM_le _ ((wr i).lf 0) (install i).time)
  exact (((const 500000).mul installCost).mul hp).of_le (fun i => Machine.cost_andThenLin_le_mul ..)

noncomputable def args (i : Args) : BLSClosedDriver.Arg :=
  let r : BLSClosedDriver.Stages 2 := ⟨BLSAccess.setup i.A.time (install i),
    Fin.lastCases (BLSAccess.fetch (B i)).M (fun j => (BLSFuelMachine.wrap (B i) (service i (decide (j=1)) (B i)).M).M),
    (BLSAccess.finish (B i) (terminal i (B i)).M).M,k i.p,cap i.p i.Q (W i) i.A.time,k i.p+n i.p⟩
  ⟨2,by decide,r,i.A⟩

theorem components : P (fun i => BLSClosedDriver.size (args i)) := by
  have ha : P (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have hf := costOf (exitStage (costOf (terminalBound B packetBound)) B packetBound)
  have fetchCost := costOf (fetch B packetBound)
  have ports : P (fun i => ∑ j,(((args i).stages.ports j).cost)) := by
    let ports (i : Args) : Fin 3 → ℕ := fun j => ((args i).stages.ports j).cost
    change P (fun i => ∑ j : Fin 3,ports i j)
    simp only [Fin.sum_univ_three]
    exact ((wrapped false).add (wrapped true)).add fetchCost
  exact (((((ha.add setupCost).add hf).add keyWidth).add capBound).add (keyWidth.add baseWidth)).add ports

theorem total : ∃ K d : ℕ,∀ i : Args,
    (BLSClosedDriver.machine (args i).stages (args i).A).cost ≤ K*(size i+1)^d :=
  rebase (s:=BLSClosedDriver.size) (f:=fun i => (BLSClosedDriver.machine i.stages i.A).cost) args BLSClosedDriver.total components

/-- The two arithmetic charges are the actual published circuit bounds for scalar multiplication
and the final unmasking circuit. Every other service is included in the polynomial. -/
theorem uniform : ∃ K d : ℕ,∀ {I : Type} [Fintype I] [DecidableEq I] (G : Certified.Params)
    (code : I ↪ ROM.Word) (R : Message code) (Q t L : ℕ) (A : Machine 2),
    (BLSClosedSingle.machine G code R Q t L A).cost ≤
      K*(size ⟨G,_,R,Q,t,L,A⟩+1)^d := by
  obtain ⟨K,d,h⟩ := total
  refine ⟨K,d,?_⟩
  intro I _ _ G code R Q t L A
  exact h ⟨G,_,R,Q,t,L,A⟩

end Foundations.BLSNativeCost
