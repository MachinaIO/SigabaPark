import Definitions.Def_Foundations_FDHRuntimeWires

/-! # Dynamic branch control for an FDH image-only oracle
One installed transition table handles every possible target message and
challenge image. It decrements the runtime slot, latches the queried
message at the successful pivot, and selects the cached or programmed reply. -/
namespace Foundations.FDHRuntimePhase
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds FDHRuntimeWires
open SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM
open FDHDynamicSlot
def tagP : Phase → Word
  | .waiting _ => []
  | .planted _ => [true]
  | .failed => [false]
def dataP : Phase → Word
  | .waiting j => List.replicate j true
  | .planted m => m
  | .failed => []
def bit (b : Bool) : Word := if b then [true] else []
def pkt (r : Word) (p : Phase) (cache : Word) := encodeTuple [r,tagP p,dataP p,cache]
def source (p : Phase) (q y normal old next : Word) (pub usable : Bool) :=
  encodeTuple [tagP p,dataP p,q,y,normal,old,next,bit pub,bit usable]
def transition (p : Phase) (q y normal old next : Word) (pub usable : Bool) :=
  match p with
  | .failed => pkt [] .failed old
  | .waiting 0 => if usable then pkt y (.planted q) old else pkt [] .failed old
  | .waiting (j+1) => pkt normal (.waiting j) next
  | .planted m => if q=m then pkt (if pub then y else []) (.planted m) old else pkt normal (.planted m) next

def tailP : Prog 42 := .prim (.copy 41 0) ⨾ .prim (.tail 41)
noncomputable def tailW (u : Wire FDHRuntimeWires.input) : Wire FDHRuntimeWires.input :=
  u.feed (fun i => ⟨pM tailP (u.gate i).bound,_,cost_pM_le _ (show tailP.LoopFree from ⟨trivial,trivial⟩) _⟩)
    (fun i x => (u.value i x).tail) (by
      intro i x
      rw [run_pM _ (show tailP.LoopFree from ⟨trivial,trivial⟩) (show tailP.CoinFree from rfl) _ _ (u.fits ..)]
      simp [tailP,run_seq,run_prim,Prim.apply,inputStore])
    (by have h := u.cost
        exact (const KM).mul (((h.add (const 2)).add (const 1)).pow 2))
noncomputable def controller : Wire FDHRuntimeWires.input :=
  let choose := @IDMarkedDispatch.choose _ _ FDHRuntimeWires.input
  let blank := literal FDHRuntimeWires.input []
  let yes := literal FDHRuntimeWires.input [true]
  let no := literal FDHRuntimeWires.input [false]
  let dead := tupleW [blank,no,blank,field 5]
  let mark := tupleW [field 3,yes,field 2,field 5]
  let count := tupleW [field 4,blank,tailW (field 1),field 6]
  let pending := choose (field 1) blank (choose (field 8) yes mark dead) count
  let target := tupleW [choose (field 7) yes (field 3) blank,yes,field 1,field 5]
  let other := tupleW [field 4,yes,field 1,field 6]
  choose (field 0) blank pending (choose (field 0) yes (choose (field 2) (field 1) target other) dead)
noncomputable def machine (B : ℕ) := (controller.gate B).M

theorem run (B : ℕ) (p : Phase) (q y normal old next : Word) (pub usable : Bool)
    (fit : (source p q y normal old next pub usable).length≤B) :
    (machine B).run (source p q y normal old next pub usable)=PMF.pure (transition p q y normal old next pub usable) := by
  let d : FDHRuntimeWires.input.D B := ⟨_,fit⟩
  change (controller.gate B).M.run (FDHRuntimeWires.input.word B d)=_
  rw [controller.run]
  have sel (a b t f : Wire FDHRuntimeWires.input) :
      (IDMarkedDispatch.choose a b t f).value B d=(if a.value B d=b.value B d then t.value B d else f.value B d) := rfl
  have fld (j : ℕ) : (field j).value B d=[tagP p,dataP p,q,y,normal,old,next,bit pub,bit usable].getD j [] := by
    rw [field,value_at];exact nth_tuple _ _
  have dec (w : Wire FDHRuntimeWires.input) : (tailW w).value B d=(w.value B d).tail := rfl
  simp only [controller,sel,tuple_value,List.map_cons,List.map_nil,dec,fld]
  cases p with
  | failed => rfl
  | waiting j => cases j <;> cases usable <;> rfl
  | planted m => by_cases h : q=m <;> cases pub <;> simp [tagP,dataP,List.getD,bit,literal,transition,pkt,h]

theorem uniform : ∃ K d : ℕ,∀ B,(machine B).cost≤K*(B+1)^d := by
  obtain ⟨K,d,h⟩ := controller.cost
  exact ⟨K,d,fun B => (controller.gate B).cost.trans (h B)⟩
end Foundations.FDHRuntimePhase
