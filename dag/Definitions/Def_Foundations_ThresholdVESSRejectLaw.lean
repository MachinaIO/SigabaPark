import Definitions.Def_Foundations_ThresholdVESSTotalParse

/-! Rejected proof bytes still cause exactly the public hash lookup made by
the protocol. A transcript can be accepted only in the declared layout. -/
namespace Foundations.ThresholdVESSRejectLaw
open SigabaNeo Cslib ROM RSAHashStages ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSBoardCheck (frameSizes baseSize)
open ThresholdVESSFixedProof (salt raw)
open ThresholdVESSProgrammedProof (reply)
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
def A (N d w : ℕ) := count (Coord N d)*(2*w+1)
def S (N d b : ℕ) := b*count (Slot N d)
noncomputable def candidate (N d w b n : ℕ) := ThresholdVESSFixedProof.canonical n (A N d w) (S N d b) (baseSize N d w) (baseSize N d w)
def Well (N d w b n : ℕ) (p : Word) := ∃ x a s u v : Word, x.length=n ∧
  [a,s,u,v].map List.length=frameSizes N d w b ∧ p=reply x (encodeTuple [a,s,u,v])
theorem well (N d w b n : ℕ) (p : Word) : p=candidate N d w b n p ↔ Well N d w b n p :=
  ThresholdVESSFixedProof.shape .. 

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

theorem width (w b n : ℕ) (p : Word) (ok : Well N d w b n p) :
    (ThresholdVESSPublicVerify.address H g pk x B w b p).length=ThresholdVESSSaltedCompleteness.cap N k d w b n := by
  obtain ⟨salt,a,s,u,v,len,shape,rfl⟩ := ok
  have de : decodeTuple 2 (reply salt (encodeTuple [a,s,u,v]))=[salt,encodeTuple [a,s,u,v]] := decodeTuple_encodeTuple [salt,_]
  have dr : decodeTuple 4 (encodeTuple [a,s,u,v])=[a,s,u,v] := decodeTuple_encodeTuple [a,s,u,v]
  have ha : a.length=A N d w := (List.cons.inj shape).1
  simp only [ThresholdVESSPublicVerify.address,de,List.getD_cons_zero,List.getD_cons_succ,ThresholdVESSProgrammedProof.head,dr,
    ThresholdVESSProgrammedProof.addr,ThresholdVESSSaltedROM.statement,enc_len,List.map_cons,List.map_nil,
    ThresholdVESSRawWires.fields_len,PrimeShamirTapeSchemes.pack_length,ha,len,ThresholdVESSSaltedCompleteness.cap,A]

theorem reject (w b n : ℕ) (h : ROM.Params) (p : Word) (st : ROM.State)
    (wrong : ¬(Well N d w b n p ∧ ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput)) :
    ThresholdVESSPublicVerify.run H g pk x B w b n h p st =
      (hash h true (ThresholdVESSPublicVerify.address H g pk x B w b p) st).map (fun y => (false,y.2)) := by
  unfold ThresholdVESSPublicVerify.run
  apply congrArg (fun f => (hash h true _ st).map f)
  funext y
  refine Prod.ext ?_ rfl
  apply decide_eq_false
  rintro ⟨len,cap,canonical,eq⟩
  have rep : Well N d w b n p := by
    rw [eq] at canonical
    refine ⟨_,_,_,_,_,len,?_,canonical⟩
    simp [frameSizes,baseSize,enc_len,bytes,ThresholdRSAUnitTape.word,List.map_ofFn,List.ofFn_const,Function.comp_def,Nat.mul_comm] <;> ring
  exact wrong ⟨rep,(width H g pk x B w b n p rep) ▸ cap⟩
end Foundations.ThresholdVESSRejectLaw
