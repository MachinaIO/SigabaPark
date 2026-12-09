import Definitions.Def_Foundations_ThresholdVESSNormalize
import Definitions.Def_Foundations_ThresholdVESSBoardCost

/-! Public packet wiring between the native dealer board, the statement
matrix and the common-challenge proof tape. The frame offsets are fixed by
the word width and the dealer's actual commitment/ciphertext ordering. -/
namespace Foundations.ThresholdVESSRawWires
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashWires RSAHashStages ShamirRoot ThresholdVESSSimSchedule ThresholdVESSNormalize
open ThresholdVESSLinearTape (catWords cat_eval)
open ThresholdVESSBoardTape (Job roster)
variable {q N d k P : ℕ} [Fact q.Prime] [NeZero P]

def getFrame (w i reg : ℕ) : Expr := .payload w (.drop (i*(2*w+1)) (.reg reg))
theorem get (w : ℕ) {A : Type} [BEq A] [LawfulBEq A] (xs : List A) (f : A → List Bool) (lens : ∀ a,(f a).length=w) (a : A) (ha : a∈xs) :
    payload false w ((encodeTuple (xs.map f)).drop (xs.idxOf a*(2*w+1)))=f a := by
  induction xs with
  | nil => simp at ha
  | cons h xs ih =>
    change payload false w ((Turing.MultiTapeTM.frame (f h)++encodeTuple (xs.map f)).drop _) = _
    by_cases eq : h=a
    · subst h;simp only [List.idxOf_cons_self,Nat.zero_mul,List.drop_zero];simpa only [lens] using payload_frame (f a) (encodeTuple (xs.map f))
    · have ne : ¬a==h := by simpa using Ne.symm eq
      have mem : a∈xs := (List.mem_cons.mp ha).resolve_left (Ne.symm eq)
      have off := Turing.MultiTapeTM.length_frame (f h)
      rw [lens] at off
      rw [List.idxOf_cons];simp only [beq_iff_eq,Ne.symm eq,eq,ite_false,Bool.false_eq_true]
      rw [show (xs.idxOf a+1)*(2*w+1)=(Turing.MultiTapeTM.frame (f h)).length+xs.idxOf a*(2*w+1) by rw [off];ring,List.drop_append]
      rw [List.drop_eq_nil_iff.mpr (Nat.le_add_right _ _),List.nil_append,Nat.add_sub_cancel_left]
      exact ih mem

def rawWidths (N k d w b : ℕ) := [b,w,w*N,(k+N*(d*2))*(2*w+1)]
def source (w : ℕ) : Source N k d → Expr
  | .inl _ => .reg 1
  | .inr (.inl i) => ThresholdVESSBoardTape.read w (i.val*w) 2
  | .inr (.inr j) => getFrame w ((roster k N d).idxOf j) 3
noncomputable def collect (N k d w : ℕ) := tuple [catWords (List.ofFn fun i : Fin (count (Source N k d)) => source w ((idx _).symm i))]
noncomputable def side (N d w : ℕ) (f : Bool) := catWords (List.ofFn fun i : Fin (count (Coord N d)) =>
  getFrame w (idx (Target N d) (f,(idx _).symm i)).val 0)
noncomputable def deliver (N d w : ℕ) := tuple [.reg 1,side N d w true,side N d w false]

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : ThresholdVESSBitPlan.Board (Additive H) N k d)
def fields (w b : ℕ) (c : ZMod q) := [toBits b c.val,ThresholdRSAUnitTape.word w g.toMul.val,
  ThresholdVESSSimBatch.bases w (fun i => (pk i).toMul.val),ThresholdVESSBoardProof.encode H w d B]
theorem fields_len (w b : ℕ) (c : ZMod q) : (fields H g pk B w b c).map List.length=rawWidths N k d w b := by
  simp [fields,rawWidths,ThresholdVESSBoardProof.encode,GGM.length_encodeTuple',List.map_map,Function.comp_def,
    ThresholdRSAUnitTape.word,List.map_const',ThresholdVESSBoardCost.roster_length]

theorem all_jobs (j : Job k N d) : j∈roster k N d := by
  rcases j with j|⟨i,j,t⟩; · simp [roster]
  cases t <;> simp [roster]

theorem collect_run (w b : ℕ) (c : ZMod q) :
    eval id (encodeTuple (fields H g pk B w b c)) (fields H g pk B w b c) (collect N k d w)=encodeTuple
      [ThresholdVESSSimBatch.bases w (fun i => (data g pk B ((idx _).symm i)).toMul.val)] := by
  let ws := fields H g pk B w b c
  have one (j : Source N k d) : eval id (encodeTuple ws) ws (source w j)=ThresholdRSAUnitTape.word w (data g pk B j).toMul.val := by
    rcases j with _|i|j
    · rfl
    · exact ThresholdVESSBoardTape.field _ (fun _ => by simp [ThresholdRSAUnitTape.word]) _
    · let f := fun j : Job k N d => ThresholdRSAUnitTape.word w (data g pk B (.inr (.inr j))).toMul.val
      have eq : ThresholdVESSBoardProof.encode H w d B=encodeTuple ((roster k N d).map f) := by
        apply congrArg encodeTuple;apply List.map_congr_left;intro j _
        rcases j with j|⟨i,j,t⟩; · rfl
        cases t <;> rfl
      change payload false w ((ThresholdVESSBoardProof.encode H w d B).drop ((roster k N d).idxOf j*(2*w+1)))=f j
      rw [eq]
      exact get w (roster k N d) f (fun _ => by simp [f,ThresholdRSAUnitTape.word]) j (all_jobs j)
  simp only [collect,eval_tuple,List.map_cons,List.map_nil,cat_eval,List.map_ofFn,Function.comp_def,one,ws,
    ThresholdVESSSimBatch.bases,ThresholdVESSBoardTape.flat]

end Foundations.ThresholdVESSRawWires
