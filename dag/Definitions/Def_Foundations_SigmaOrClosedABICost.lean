import Definitions.Def_Foundations_SigmaOrClosedABI

/-! Uniform cost of the entire native OR interface, including witness dispatch,
both native verifier adapters and both tagged witness extractors. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
namespace Foundations.SigmaOrClosedABICost
open SigabaNeo Cslib ShamirRoot GQTape GQCost RSAHashWires RSAHashStages MerkleBounds SigmaAndABI SigmaShares
open SigmaAndClosedCost SigmaOrClosedProver SigmaOrClosedABI
abbrev P := SigmaAndClosedCost.P

local macro "arithP" : tactic => `(tactic|
  ((try simp only [localLen,rLen,rSizes,cSizes,privateWidth,wt,stateLen,real,args1,x,y,responsePacket,rArgs,simInput,
    eSizes,eInputs,frame3,SigmaOrClosedPublic.parts,SigmaOrClosedPublic.sizes,SigmaOrClosedExtract.localSizes,
    SigmaOrClosedExtract.order,SigmaOrClosedExtract.tagged,bytes,width,tuple,limbs2,firstField,secondField,List.cons_append,List.nil_append,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true])
  <;> with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul |
      (apply linear;intro i;unfold SigmaAndClosedCost.size localSize;omega)))

theorem routeP (ks : Input → List ℕ) (e : Input → Expr) (n : P (fun i => bytes (ks i)))
    (w : P (fun i => width (bytes (ks i)) (ks i) (e i))) : P (fun i => (route (ks i) (e i)).M.cost) :=
  (rt _ _ n w).of_le (fun _ => Stage.cost _)
theorem routeNP (n : Input → ℕ) (e : Input → Expr) (hn : P n) (hw : P (fun i => width (n i) [] (e i))) :
    P (fun i => (routeN (n i) [] (e i)).M.cost) := (wire hn hw).of_le (fun _ => Stage.cost _)
theorem liftShares (f : SigmaSharesCost.Inputs → ℕ) (g : Input → SigmaSharesCost.Inputs)
    (hf : SigmaSharesCost.P f) (hg : P (fun i => SigmaSharesCost.size (g i))) : P (fun i => f (g i)) := by
  obtain ⟨C,d,h⟩ := hf
  exact ((MerkleBounds.const C).mul ((hg.add (MerkleBounds.const 1)).pow d)).of_le (fun i => h (g i))

theorem firstP (side : Bool) : P (fun i => (first side i.A i.B i.p i.h).M.cost) := by
  unfold SigmaOrClosedProver.first
  apply join
  · apply routeP;all_goals cases side <;> arithP
  · let q (i : Input) : SigmaSharesCost.Inputs := ⟨localLen side i.A,localLen (!side) i.B,i.h,i.A.commit,i.B.commit,
      stateLen side i.A,stateLen (!side) i.B,i.A.impl.machine (alg side),i.B.impl.machine (alg (!side))⟩
    apply liftShares _ q ((SigmaOrProverCost.firstP side).of_le (fun _ => Stage.cost _))
    have m := Acost (alg side);have n := Bcost (alg (!side))
    simp only [q,SigmaSharesCost.size];cases side <;> simp only [Bool.not_true,Bool.not_false] at n <;> arithP

theorem realP (side : Bool) : P (fun i => (realResponse (real side i.A i.B)).M.cost) := by
  cases side <;> unfold realResponse <;> apply join
  · exact Bcost SigmaProtocol.Alg.respond
  · apply routeP <;> arithP
  · exact Acost SigmaProtocol.Alg.respond
  · apply routeP <;> arithP

theorem secondP (side : Bool) : P (fun i => (second side i.A i.B i.p i.h).M.cost) := by
  unfold second
  apply join
  · apply routeP;all_goals cases side <;> arithP
  · apply join
    · let q (i : Input) : SigmaSharesCost.Inputs := ⟨0,0,i.h,rLen side i.A,rLen (!side) i.B,0,(real side i.A i.B).response,
        (realResponse (real side i.A i.B)).M,(realResponse (real side i.A i.B)).M⟩
      apply liftShares _ q ((SigmaOrProverCost.replyP side).of_le (fun _ => Stage.cost _))
      have m := realP side
      simp only [q,SigmaSharesCost.size];cases side <;> simp only [real,Bool.false_eq_true,ite_false,ite_true] at m <;> arithP
    · apply routeNP <;> arithP

theorem chooseP (l r o : Input → ℕ) (L R : Input → Machine) (hl : P l) (hr : P r) (ho : P o)
    (ha : P (fun i => (L i).cost)) (hb : P (fun i => (R i).cost)) :
    P (fun i => (SigmaOrClosedChoice.choose (o i) (l i) (r i) (L i) (R i)).M.cost) := by
  obtain ⟨C,d,h⟩ := SigmaOrClosedChoice.uniform
  exact ((MerkleBounds.const C).mul ((((((ho.add hl).add hr).add ha).add hb).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i => h ⟨_,_,_,_,_⟩)

theorem commitP : P (fun i => (commit i.A i.B i.p i.h).M.cost) := by
  apply chooseP _ _ _ _ _ ?_ ?_ ?_ (firstP true) (firstP false) <;> arithP

theorem responseP : P (fun i => (respond i.A i.B i.p i.h).M.cost) := by
  apply chooseP _ _ _ _ _ ?_ ?_ ?_ (secondP true) (secondP false) <;> arithP

theorem simP : P (fun i => (simulator i.A i.B i.p i.h).M.cost) := by
  unfold simulator
  apply join
  · apply routeP <;> arithP
  · let q (i : Input) : SigmaSharesCost.Inputs := ⟨localLen false i.A,localLen false i.B,i.h,i.A.commit,i.B.commit,i.A.response,i.B.response,
      i.A.impl.machine SigmaProtocol.Alg.simulate,i.B.impl.machine SigmaProtocol.Alg.simulate⟩
    apply liftShares _ q (SigmaSharesCost.simulationP.of_le (fun _ => Stage.cost _))
    have l := Acost SigmaProtocol.Alg.simulate;have r := Bcost SigmaProtocol.Alg.simulate
    simp only [q,SigmaSharesCost.size];arithP

theorem adapted (side : Bool) : P (fun i => (SigmaOrClosedExtract.component side (real side i.A i.B) i.h).M.cost) := by
  unfold SigmaOrClosedExtract.component
  apply join
  · apply routeP;all_goals cases side <;> arithP
  · apply join
    · cases side
      · exact Bcost SigmaProtocol.Alg.extract
      · exact Acost SigmaProtocol.Alg.extract
    · apply routeP;all_goals cases side <;> arithP

theorem extP : P (fun i => (extractor i.A i.B i.p i.h).M.cost) := by
  unfold extractor
  apply join
  · apply routeP <;> arithP
  · let q (i : Input) : SigmaSharesCost.Inputs := ⟨bytes (SigmaOrClosedExtract.localSizes i.A),bytes (SigmaOrClosedExtract.localSizes i.B),
      i.h,0,0,0,0,(SigmaOrClosedExtract.component true i.A i.h).M,(SigmaOrClosedExtract.component false i.B i.h).M⟩
    apply liftShares _ q SigmaOrFork.uniform
    have l : P (fun i => (SigmaOrClosedExtract.component true i.A i.h).M.cost) := adapted true
    have r : P (fun i => (SigmaOrClosedExtract.component false i.B i.h).M.cost) := adapted false
    simp only [q,SigmaSharesCost.size];arithP

theorem uniform : ∃ C d : ℕ,∀ (A B : Interface) (pw : List Bool) (h : ℕ),
    SigmaProtocol.cost (SigmaOrClosedABI.implementation A B pw h) ≤ C*(SigmaAndClosedCost.size (SigmaAndClosedPacket.input A B pw h)+1)^d := by
  obtain ⟨C,d,hV⟩ := SigmaOrClosedPublic.uniform
  have v : P (fun i => C*(SigmaAndClosedCost.size i+1)^d) := ⟨C,d,fun _ => le_rfl⟩
  obtain ⟨K,e,h⟩ := commitP.add (responseP.add (v.add (extP.add simP)))
  refine ⟨K,e,fun A B pw h' => ?_⟩
  apply le_trans _ (h (SigmaAndClosedPacket.input A B pw h'))
  have bound := hV A B pw h'
  simp only [SigmaProtocol.cost,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right bound _) _) _

end Foundations.SigmaOrClosedABICost
