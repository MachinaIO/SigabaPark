import Definitions.Def_Foundations_IDNativeOutput
import Definitions.Def_Foundations_SchnorrID_SimNParse
/-! # Local normalized verifier transitions after challenge or verdict delivery
Every used slot retains its commitment, challenge and optional winning response.
A malformed finish leaves a pending slot live. -/
namespace Foundations.IDSlotTransition
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open IDHostCircuit IDNormalSlot
open IDRequestRoute (slot)
open GlueP GGMHM
def inp {h : ℕ} (st : Slot h) (q c : W) (hit : Bool) := encodeTuple [slot st,q,c,[hit]]
noncomputable def gate (opening : Bool) : Wire IDNativeOutput.raw :=
  let a := IDNativeOutput.raw
  let w := root a
  let s := w.atField 0
  let q := w.atField 1
  let c := w.atField 2
  let yes := literal a [true]
  let no := literal a []
  let old := no.pair s
  let t := s.atField 1
  let d := s.atField 2
  let z := q.atField 1
  let hit := w.atField 3
  let test := IDMarkedDispatch.choose
  if opening then test s no ((tupleW [no,c]).pair (tupleW [yes,q,c])) old
  else
    let closed := tupleW [literal a [false],t,d,test hit yes (tupleW [z]) no]
    let record := test q (tupleW [no,z]) (hit.pair closed) old
    test (s.atField 0) yes record old
noncomputable def transfer {h : ℕ} (opening : Bool) (st : Slot h) (q : W) (c : IDNamedFork.C h) (hit : Bool) : W × Slot h :=
  if opening then match st with
    | .unused => openReply q c
    | _ => ([],st)
  else match st with
    | .pending t d => match SchnorrID.finZ q with
      | none => ([],st)
      | some z => ([hit],.closed t d (if hit then some z else none))
    | _ => ([],st)
theorem execution {h : ℕ} (opening : Bool) (st : Slot h) (q : W) (c : IDNamedFork.C h) (hit : Bool) (N : ℕ)
    (len : (inp st q (List.ofFn c) hit).length≤N) :
    ((gate opening).gate N).M.run (inp st q (List.ofFn c) hit)=
      PMF.pure (let u := transfer opening st q c hit;encodeTuple [u.1,slot u.2]) := by
  let x : IDNativeOutput.raw.D N := ⟨_,len⟩
  apply ((gate opening).run N x).trans
  apply congrArg PMF.pure
  have f (u : Wire IDNativeOutput.raw) (k : ℕ) := value_at u k N x
  have tup (ws : List (Wire IDNativeOutput.raw)) := tuple_value ws N x
  have pair (u v : Wire IDNativeOutput.raw) : (u.pair v).value N x=encodeTuple [u.value N x,v.value N x] := rfl
  have test (a b c d : Wire IDNativeOutput.raw) : (IDMarkedDispatch.choose a b c d).value N x=
    (if a.value N x=b.value N x then c.value N x else d.value N x) := rfl
  have lit (w : W) : (literal IDNativeOutput.raw w).value N x=w := rfl
  have raw : (root IDNativeOutput.raw).value N x=inp st q (List.ofFn c) hit := rfl
  have can (z : W) : SchnorrID.finZ q=some z ↔ q=encodeTuple [[],z] := by
    simpa [encodeTuple_cons,encodeTuple_nil,frame] using SchnorrID.SimN.finZ_eq_some_iff q z
  cases opening <;> cases st <;> simp only [gate,ite_false,ite_true,Bool.false_eq_true,transfer,openReply,raw,
      test,pair,tup,List.map_cons,List.map_nil,f,lit,inp,nth_tuple,List.getD_cons_zero,List.getD_cons_succ,slot]
  all_goals try simp only [encodeTuple_cons,encodeTuple_nil,frame,List.append_assoc,List.nil_append,List.append_nil,reduceCtorEq,ite_false,ite_true]
  all_goals try rfl
  all_goals cases ez : SchnorrID.finZ q with
  | none =>
    have bad : q≠encodeTuple [[],nth 1 q] := by intro eq; have H := (can _).mpr eq;rw [ez] at H;contradiction
    simp [encodeTuple_cons,encodeTuple_nil,frame] at bad
    simp [ez,bad]
  | some z =>
    have ok := (can _).mp ez
    have v : nth 1 q=z := by rw [ok];simp [nth_tuple,List.getD]
    cases hit <;> simp only [v] <;> simp [ez,ok,encodeTuple_cons,encodeTuple_nil,frame]
end Foundations.IDSlotTransition
