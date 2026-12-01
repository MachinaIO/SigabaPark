import Definitions.Def_Foundations_SigmaBookReplay
import Definitions.Def_Foundations_SigmaReplayJobPreparation
import Definitions.Def_Foundations_IDCompiledCost
import Definitions.Def_Foundations_IDPhysicalFork

/-! Replay any clocked verifier-query machine on a corrected pair of tapes.
The native pass records commitments in chronological order. A prover encodes
its nomination set by B leading bitmap bits in its ordinary output, followed
by the responses. The machine can emit this bitmap independently of the
encoding chosen for the responses. -/
namespace Foundations.SigmaBookBitmap
open SigabaNeo Cslib IDNamedFork IDCompiledCost IDBankRouting GQTape ShamirRoot RSAHashWires RSAHashStages
open SigmaReplayTapeLayout SigmaReplayJobPreparation MerkleBounds GQCost
def block (h i : ℕ) : Expr := .take h (.drop (i*h) (.reg 1))
def bank (B h : ℕ) := tuple (List.ofFn fun i : Fin B => block h i)
def assemble (B h : ℕ) (x : W) := tuple [tuple [.reg 0,.literal x],bank B h,.literal []]
noncomputable def prep (g B h : ℕ) (x : W) := route [g,B*h] (assemble B h x)
def cap (g : ℕ) (x : W) := 2*(g+x.length)+2
noncomputable def logMachine (A : Machine 1) (x : W) (g B h : ℕ) :=
  (prep g B h x).M.andThenLin (IDCompiledPass.machine A (cap g x) B h)
noncomputable def bitmap (A : Machine 1) (x : W) (g B h : ℕ) :=
  SigmaReplayFixedWidth.backend B (logMachine A x g B h)
theorem chunk {B h : ℕ} (v : Fin B → C h) (i : Fin B) :
    ((full v).drop (i.val*h)).take h=List.ofFn (v i) := by
  let xs := blocks v
  have len : (xs.take i.val).flatten.length=i.val*h := by
    rw [lengths (w:=h) _ (by intro w hw;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hw);simp)]
    simp [xs,blocks,Nat.min_eq_left i.isLt.le]
  have flatten : full v=(xs.take i.val).flatten++List.ofFn (v i)++(xs.drop (i.val+1)).flatten :=
    (SigmaReplayTapeLayout.split v i).symm
  rw [flatten,←len,List.append_assoc,List.drop_left,List.take_append_of_le_length (by simp)]
  simp
theorem input_run {g B h : ℕ} (x bits : W) (wide : bits.length=g) (v : Fin B → C h) :
    (prep g B h x).M.run (encodeTuple [bits,full v])=
      PMF.pure (enc (IDPairLoader.outer bits x,List.ofFn v,[])) := by
  have H := route_run [g,B*h] (assemble B h x) [bits,full v] (by simp [wide,SigmaReplayTapeLayout.width])
  apply H.trans
  apply congrArg PMF.pure
  have each (i : Fin B) : eval id (encodeTuple [bits,full v]) [bits,full v] (block h i)=List.ofFn (v i) := by
    simpa [block,eval] using chunk v i
  simp [assemble,bank,eval_tuple,eval,enc,IDChallengeBankTape.answers,IDChallengeBankTape.history,
    List.map_ofFn, Function.comp_def,each,IDPairLoader.outer,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil]
  simp [block,eval,chunk]
theorem recorded {g B h : ℕ} (A : Machine 1) (x bits : W) (wide : bits.length=g) (v : Fin B → C h) :
    let z := evaluate A x bits v
    let src := IDPairLoader.outer bits x
    (logMachine A x g B h).run (encodeTuple [bits,full v])=
      PMF.pure (Inline.pairOut z.1 (enc (src,(List.ofFn v).drop z.2.length,z.2.take B))) := by
  rw [logMachine,Machine.run_andThenLin,input_run _ _ wide,PMF.pure_bind]
  exact IDCompiledPass.execution A _ _ _ _ (by simp [IDPairLoader.outer,Turing.MultiTapeTM.length_frame,wide,cap];omega)
theorem firstBits (l rest : W) : SigmaReplayFixedWidth.norm l.length (l++rest)=l := by
  apply List.ext_getElem
  · simp [SigmaReplayFixedWidth.size]
  · intro i _ hi
    simp [SigmaReplayFixedWidth.norm,SigmaReplayFixedWidth.wiresAt,RSAHashWires.read,SigabaNeo.Tape.hd,List.head?_drop,
      List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
theorem nomination {g B h : ℕ} (A : Machine 1) (x bits marks tail : W) (wide : bits.length=g)
    (v : Fin B → C h) (out : (evaluate A x bits v).1=marks++tail) (length : marks.length=B) :
    (bitmap A x g B h).run (encodeTuple [bits,full v])=PMF.pure marks := by
  rw [bitmap,SigmaReplayFixedWidth.run,recorded A x bits wide v,PMF.pure_map]
  simp only [Inline.pairOut,out,List.append_assoc,←length,firstBits]
end Foundations.SigmaBookBitmap
