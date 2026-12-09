import Definitions.Def_Foundations_IDResumeExecution
import Definitions.Def_Foundations_IDResponseCheck
/-! # Reading the verifier inputs from the persistent register word
The public verification key lives in the saved state. A malformed request
selects an unused row. The dummy challenge for an unused row has the same
width as every real challenge supplied to the native verifier. -/
namespace Foundations.IDCheckedRegisters
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open IDHostCircuit IDNormalSlot MerkleBounds GGMHM GlueP ElGamalM
open IDNamedFork (C)
structure Arg where
  p : ID.Params
  I : Impl ID.sig
  r : ℕ
  h : ℕ
  N : ℕ
def size (i : Arg) := i.N+i.r+i.h+(ID.paramsWord i.p).length+(i.I.machine ID.Alg.verify1).cost+(i.I.machine ID.Alg.verify2).cost
def store {r h : ℕ} (vk : W) (s : IDSessionResume.State r h) := encodeTuple [vk,IDResumeRegisters.word s]
def source {r h : ℕ} (q vk : W) (s : IDSessionResume.State r h) := encodeTuple [q,store vk s]
abbrev inWord {h : ℕ} (recv : Option (C h)) := recv.elim [] List.ofFn
def challenge {h : ℕ} (recv : Option (C h)) := recv.getD (fun _ => false)
structure Data (i : Arg) where
  q : W
  vk : W
  s : IDSessionResume.State i.r i.h
  recv : Option (C i.h)
  keep : W → W
  good : W → W → W → Prop
  laws : IDDirectBridge.Laws i.p i.I i.h vk keep good
  cap : (encodeTuple [source q vk s,inWord recv]).length ≤ i.N
abbrev input : Input Arg size where
  D := Data
  word := fun _ v => encodeTuple [source v.q v.vk v.s,inWord v.recv]
  cap := Arg.N
  fits := fun _ v => v.cap
  poly := linear (by intro i;unfold size;omega)
theorem pr : Poly size Arg.r := linear (by intro i;unfold size;omega)
noncomputable def param {I : Type} {z : I → ℕ} (a : Input I z) (w : I → W) (bound : Poly z (fun i => (w i).length)) : Wire a where
  value := fun i _ => w i
  gate := fun i => (literal a (w i)).gate i
  run := fun i v => (literal a (w i)).run i v
  cost := by
    simp only [literal,pcount_putW]
    have cap := a.poly
    repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
noncomputable def zero := param input (fun i => List.replicate i.h false)
  (linear (by intro i;simp [size];omega))
noncomputable def fill (u : Wire input) := IDMarkedDispatch.choose u (literal input []) zero u
theorem fillC (u : Wire input) (i : Arg) (v : Data i) (x : Option (C i.h)) (eq : u.value i v=inWord x) :
    (fill u).value i v=List.ofFn (challenge x) := by
  change (if u.value i v=[] then List.replicate i.h false else u.value i v)=_
  rw [eq]
  cases x with
  | none => simp [challenge,inWord,List.ofFn_const]
  | some x =>
    have f (w : W) (len : w.length=i.h) : (if w=[] then List.replicate i.h false else w)=w := by
      cases w with
      | nil => simp at len;simp [len.symm]
      | cons => simp
    exact f (List.ofFn x) (List.length_ofFn ..)
noncomputable def read (i : Arg) (d : Data i) := IDRepeatedHost.readSlot (r:=i.r) d.q
noncomputable def chosen (i : Arg) (d : Data i) : Slot i.h :=
  (read i d).elim .unused (fun a => d.s.1.1.2 a.1)
def commitment {h : ℕ} : Slot h → W | .unused => [] | .pending t _ | .closed t _ _ => t
def stored {h : ℕ} : Slot h → Option (C h) | .unused => none | .pending _ c | .closed _ c _ => some c
noncomputable def qWire : Wire input := (root input).atField 0 |>.atField 0
noncomputable def stateWire : Wire input := (((root input).atField 0).atField 1).atField 1
noncomputable def keyWire : Wire input := (((root input).atField 0).atField 1).atField 0
noncomputable def recvWire : Wire input := (root input).atField 1
noncomputable def row : Wire input :=
  let n := literal input []
  IDMarkedDispatch.choose (IDSlotDecode.decode Arg.r pr qWire) n n
    (lookup Arg.r pr (qWire.atField 0) (stateWire.atField 1))
theorem fields (i : Arg) (d : Data i) :
    qWire.value i d=d.q ∧ keyWire.value i d=d.vk ∧ stateWire.value i d=IDResumeRegisters.word d.s ∧
      recvWire.value i d=inWord d.recv := by
  have f (n : ℕ) (u : Wire input) := value_at u n i d
  have rt : (root input).value i d=input.word i d := rfl
  unfold qWire keyWire stateWire recvWire
  simp only [value_at,rt]
  simp [input,source,store,nth_tuple,List.getD]
theorem row_value (i : Arg) (d : Data i) : row.value i d=IDRequestRoute.slot (chosen i d) := by
  obtain ⟨q,_,state,_⟩ := fields i d
  have valid := IDResumeLaw.decoded Arg.r pr qWire i d
  rw [q] at valid
  change (if _=[] then [] else IDHostSelect.walk i.r _ _)=_
  rw [valid]
  simp only [value_at,q,state]
  cases e : IDRepeatedHost.readSlot (r:=i.r) d.q with
  | none => simp [chosen,read,e,IDRequestRoute.slot]
  | some pair =>
    obtain ⟨j,m⟩ := pair
    have canon := (IDMarkedDispatch.read_iff ..).mp e
    have notNil : d.q≠[] := by rw [canon];simp [encodeTuple_cons,frame]
    have key : nth 0 d.q=unary j := by rw [canon,nth_tuple];rfl
    simp [e,notNil,key,chosen,read,IDResumeRegisters.word,IDResumeRegisters.bank,nth_tuple,List.getD,
      IDHostSelect.framed _ _ _ j.isLt.le,j.isLt]
end Foundations.IDCheckedRegisters
