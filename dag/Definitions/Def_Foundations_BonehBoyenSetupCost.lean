import Definitions.Def_Foundations_BonehBoyenPowerCost

/-! Full clock and description cost of producing either signature
verification key from the raw assumption ticket. The exponent and leading
constant precede every ticket, coefficient vector and pairing evaluator. -/
namespace Foundations.BonehBoyen.SetupCost
open SigabaNeo Cslib ShamirRoot PuncturedPoints RSAHashWires RSAHashStages MerkleBounds
structure Input where
  P : CP
  d : ℕ
  n : ℕ
  bb : Bool
  swap : Bool
  cs : List (F P)
  δ : F P
  E : Evaluator P.val
def ticketBytes (i : Input) := (SearchWrapper.lengths i.P.val i.d i.bb).sum
def targetBytes (i : Input) := 2*i.P.val.curve.width*i.P.val.n
def regs (i : Input) := [PowerAccumulator.pw i.P,SigningSetup.tw i.P]
def outRegs (i : Input) := targetBytes i::regs i
def pickWidth (i : Input) := width (ticketBytes i) [] (SigningSetup.pick i.P i.d)
def powerWidth (i : Input) := width (ticketBytes i) [] (PowerTicket.prep i.P i.n i.cs)
def pairWidth (i : Input) := width (bytes (regs i)) (regs i) (SigningSetup.commit i.P)
def keyWidth (i : Input) := width (bytes (outRegs i)) (outRegs i) (SigningSetup.key i.P i.bb i.swap i.δ)
def carryWidth (i : Input) := bytes [ticketBytes i,SigningSetup.tw i.P]
/-- Capacities are static lengths of explicit wire expressions, charged separately
from the installed scalar and pairing evaluators. -/
noncomputable def size (i : Input) := ticketBytes i+PowerCost.size ⟨i.P,i.n⟩+i.E.machine.cost+
  pickWidth i+powerWidth i+pairWidth i+keyWidth i+carryWidth i+bytes (regs i)+bytes (outRegs i)
abbrev B := Poly size

theorem stage_uniform : ∃ K d : ℕ,∀ i : Input,
    (SigningSetup.stage i.P i.d i.n i.bb i.swap i.cs i.δ i.E).bound≤K*(size i+1)^d := by
  change B _
  have raw : B ticketBytes := linear (by intro i;unfold size;omega)
  have ac : B (fun i => PowerCost.size ⟨i.P,i.n⟩) := linear (by intro i;unfold size;omega)
  have ev : B (fun i => i.E.machine.cost) := linear (by intro i;unfold size;omega)
  have p : B pickWidth := linear (by intro i;unfold size;omega)
  have g : B powerWidth := linear (by intro i;unfold size;omega)
  have j : B pairWidth := linear (by intro i;unfold size;omega)
  have o : B keyWidth := linear (by intro i;unfold size;omega)
  have c : B carryWidth := linear (by intro i;unfold size;omega)
  have r : B (fun i => bytes (regs i)) := linear (by intro i;unfold size;omega)
  have s : B (fun i => bytes (outRegs i)) := linear (by intro i;unfold size;omega)
  obtain ⟨k,e,h⟩ := PowerCost.uniform
  have accum := ((const k).mul ((ac.add (const 1)).pow e)).of_le (fun i => h ⟨i.P,i.n⟩)
  have poly : B (fun i => (PowerTicket.stage i.P i.d i.n i.bb i.cs).bound) :=
    GQCost.sqStage (a:=fun i => routeN (ticketBytes i) [] (PowerTicket.prep i.P i.n i.cs))
      (b:=fun i => PowerAccumulator.machine i.P i.n) (GQCost.wire raw g) accum
  have init : B (fun i => (routeN (ticketBytes i) [] (SigningSetup.pick i.P i.d)).bound) := GQCost.wire raw p
  have extraction : B (fun i => (first (carryWidth i) (PowerTicket.stage i.P i.d i.n i.bb i.cs)).bound) :=
    (((const 4).mul c).add (const 15921400)).mul poly
  have pair := GQCost.sv regs (fun i => SigningSetup.commit i.P)
    (fun i => ⟨i.E.machine,i.E.machine.cost,le_rfl⟩) r j ev
  have finish := GQCost.rt outRegs (fun i => SigningSetup.key i.P i.bb i.swap i.δ) s o
  have total : B (fun i => (SigningSetup.stage i.P i.d i.n i.bb i.swap i.cs i.δ i.E).bound) :=
    GQCost.sqStage init (GQCost.sqStage extraction (GQCost.sqStage pair finish))
  exact total

theorem uniform : ∃ K d : ℕ,∀ i : Input,
    (SigningSetup.stage i.P i.d i.n i.bb i.swap i.cs i.δ i.E).M.cost≤K*(size i+1)^d := by
  obtain ⟨K,d,h⟩ := stage_uniform
  exact ⟨K,d,fun i => (Stage.cost _).trans (h i)⟩
end Foundations.BonehBoyen.SetupCost
