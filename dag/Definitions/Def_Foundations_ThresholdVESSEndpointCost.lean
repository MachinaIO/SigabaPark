import Definitions.Def_Foundations_ThresholdVESSTotalProver
import Definitions.Def_Foundations_ThresholdVESSTotalVerifier
import Definitions.Def_Foundations_ThresholdSpanAffineCost
import Definitions.Def_Foundations_ThresholdVESSFullCost
import Definitions.Def_Foundations_GQExtractCost

/-! Polynomial resource accounting for variable-width VESS packets and
their clocked subroutines. All scales depend only on public dimensions. -/
namespace Foundations.ThresholdVESSEndpointCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib MerkleBounds ShamirRoot GQCost
open ThresholdVESSSimSchedule
structure Inputs extends ThresholdVESSFullCost.Inputs where
  salt : ℕ
  cap : ℕ
  rows : ℕ
  workspace : ℕ
  hash : ROM.Params
def size (i : Inputs) := i.N+i.k+i.d+i.w+i.b+i.t+i.salt+i.cap+i.rows+i.workspace+i.hash.maxInput+i.hash.outLen
abbrev P := Poly size
def Family (f : Inputs → ℕ → Stage) := ∀ g : Inputs → ℕ,P g → P (fun i => (f i (g i)).bound)
theorem NP : P (fun i => i.N) := linear (by intro i;unfold size;omega)
theorem kP : P (fun i => i.k) := linear (by intro i;unfold size;omega)
theorem dP : P (fun i => i.d) := linear (by intro i;unfold size;omega)
theorem wP : P (fun i => i.w) := linear (by intro i;unfold size;omega)
theorem bP : P (fun i => i.b) := linear (by intro i;unfold size;omega)
theorem tP : P (fun i => i.t) := linear (by intro i;unfold size;omega)
theorem saltP : P (fun i => i.salt) := linear (by intro i;unfold size;omega)
theorem capP : P (fun i => i.cap) := linear (by intro i;unfold size;omega)
theorem rowsP : P (fun i => i.rows) := linear (by intro i;unfold size;omega)
theorem workspaceP : P (fun i => i.workspace) := linear (by intro i;unfold size;omega)
theorem maxInputP : P (fun i => i.hash.maxInput) := linear (by intro i;unfold size;omega)
theorem outLenP : P (fun i => i.hash.outLen) := linear (by intro i;unfold size;omega)

theorem useBound {a : Inputs → Stage} (h : P (fun i => (a i).bound)) : P (fun i => (a i).M.cost) :=
  h.of_le (fun _ => Stage.cost _)
theorem fixedF (a : Inputs → Stage) (h : P (fun i => (a i).bound)) : Family (fun i _ => a i) := fun _ _ => h
theorem firstF {a : Inputs → ℕ → Stage} (h : Family a) : Family (fun i D => first D (a i D)) := by
  intro g hg
  have ha := h g hg
  unfold first Carry.onFirstFactor
  dsimp only
  with_reducible repeat' first | assumption | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem chainF {a b : Inputs → ℕ → Stage} (ha : Family a) (hb : Family b) :
    Family (fun i D => Cascade.PacketChain.chain (a i D) (b i)) := by
  intro g hg
  exact sqStage (ha g hg) (hb _ (ha g hg))
theorem carryF {a b c : Inputs → ℕ → Stage} (ha : Family a) (hb : Family b) (hc : Family c) :
    Family (fun i D => Cascade.PacketChain.carry (a i D) (b i) (c i)) :=
  chainF ha (chainF (firstF hb) hc)
theorem eqF : Family (fun _ => CurveAnswer.eqStage) := by
  intro g hg
  unfold CurveAnswer.eqStage
  dsimp only
  with_reducible repeat' first | assumption | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem cacheP : P (fun i => (FSCacheTape.machine i.rows i.workspace i.hash.outLen).cost) := by
  apply Poly.of_le (z:=size) _ (fun (i : Inputs) => FSCacheTape.cost i.rows i.workspace i.hash.outLen)
  unfold FSCacheTape.bound
  with_reducible repeat' first | assumption | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem drawP : P (fun i => (FSIndexTape.machine i.salt).cost) := by
  apply Poly.of_le (z:=size) _ (fun (i : Inputs) => FSIndexTape.cost i.salt)
  with_reducible repeat' first | assumption | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem fullP : P (fun i => (ThresholdVESSFullTape.fullTape i.P i.k i.d i.w i.b i.t i.x).cost) := by
  obtain ⟨K,e,h⟩ := ThresholdVESSFullCost.uniform
  apply Poly.of_le (z:=size) _ (fun (i : Inputs) => h i.toInputs)
  unfold ThresholdVESSFullCost.size
  with_reducible repeat' first | assumption | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem fbound (r : Fin 40) (n : ℕ) : (ThresholdVESSFixedProof.fixed r n).bound≤12*(n+1)^2 := by
  induction n with
  | zero => change 1≤12*(0+1)^2;decide
  | succ n ih =>
    simp only [ThresholdVESSFixedProof.fixed,Yao.PrepWriter.cat,Yao.PrepWriter.test,Yao.PrepWriter.lit,List.length_cons,List.length_nil]
    nlinarith
theorem fixedP (r : Fin 40) {g : Inputs → ℕ} (h : P g) : P (fun i => (ThresholdVESSFixedProof.fixed r (g i)).bound) :=
  ((const 12).mul ((h.add (const 1)).pow 2)).of_le (fun i => fbound r (g i))
theorem coinP : P (fun i => count (Coin i.N i.d)) := by
  simp only [count,Coin,Bit,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  with_reducible repeat' first | assumption | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem slotP : P (fun i => count (Slot i.N i.d)) := by
  simp only [count,Slot,Coin,Branch,Bit,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  with_reducible repeat' first | assumption | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem coordP : P (fun i => count (Coord i.N i.d)) := by
  simp only [count,Coord,Branch,Bit,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  with_reducible repeat' first | assumption | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
end Foundations.ThresholdVESSEndpointCost
