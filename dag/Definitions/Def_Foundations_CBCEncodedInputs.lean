import Definitions.Def_Foundations_CBCVariableReduction
import Definitions.Def_Foundations_CBCFixedSecurity

/-! # Variable-length wire serialization and adaptive prefix-free CBC smoothing -/
namespace Foundations.CBCEncodedInputs
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCFixedView (trees codec)
def wire {n L : ℕ} (a : CBCInput n L) := ((cbcInputBlocks a).map PRF.funWord).flatten
theorem width {n L : ℕ} (a : CBCInput n L) : (wire a).length=n*(a.1.val+1) := by
  have h (xs : List (Block n)) : (xs.map PRF.funWord).flatten.length=n*xs.length := by
    induction xs with
    | nil => simp
    | cons z xs ih => simp [ih,PRF.funWord_length,Nat.mul_add,Nat.add_comm]
  exact (h _).trans (congrArg (n*·) (length_cbcInputBlocks a))

theorem answer {n L : ℕ} (hn : 0<n) (a : CBCInput n L) (g : Block n → Block n) :
    CBCVariableLaw.answer n L hn (CBCFixedInputs.raw g) (wire a) = PRF.funWord (cbcMacFinite g a) := by
  have align : CBCVariableGate.admits n L (wire a).length := by
    rw [width];exact ⟨Nat.mul_le_mul_left n a.1.isLt,dvd_mul_right ..⟩
  have chunk (xs : List (Block n)) : ANSIRawMachine.chunk n hn (xs.map PRF.funWord).flatten=xs.map PRF.funWord := by
    induction xs with
    | nil => rw [ANSIRawMachine.chunk];simp
    | cons z xs ih =>
      have ne : PRF.funWord z≠[] := by intro e;have := PRF.funWord_length z;rw [e] at this;simp at this;omega
      simp only [List.map_cons,List.flatten_cons]
      rw [ANSIRawMachine.chunk,dif_neg (by simp [ne]),List.take_left' (PRF.funWord_length z),List.drop_left' (PRF.funWord_length z),ih]
  have z : PRF.funWord (0 : Block n)=List.replicate n false := by
    apply List.ext_getElem <;> simp [PRF.funWord] <;> intros <;> rfl
  rw [CBCVariableLaw.answer,if_pos align,wire,chunk,←z]
  exact CBCKeyedBlocks.digest n g 0 (cbcInputBlocks a)

def request {m n L : ℕ} (e : Block m → CBCInput n L) (q : W) :=
  if q.length=m then wire (e (PRF.wordFun m q)) else List.replicate (n*L+1) false

theorem length {m n L : ℕ} (e : Block m → CBCInput n L) (q : W) : (request e q).length≤n*L+1 := by
  unfold request;split
  · rw [width];exact (Nat.mul_le_mul_left n (e _).1.isLt).trans (Nat.le_succ _)
  · simp

theorem oracle {m n L : ℕ} (e : Block m → CBCInput n L) (hn : 0<n) (g : Block n → Block n) (q : W) :
    CBCVariableLaw.answer n L hn (CBCFixedInputs.raw g) (request e q) =
      if q.length=m then PRF.funWord (cbcMacFinite g (e (PRF.wordFun m q))) else [] := by
  unfold request;split
  · exact answer hn _ _
  · simp [CBCVariableLaw.answer,CBCVariableGate.admits]

theorem smooth {m n L : ℕ} (e : Block m ↪ CBCInput n L)
    (pf : ∀ x y : Block m,x≠y → ¬(cbcInputBlocks (e x)).IsPrefix (cbcInputBlocks (e y)))
    (A : Machine 1) (x : W) :
    let D := trees (m) n A x
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Block (m) → Block n)
    |prob (experiment D (U.map (fun g => cbcMacFinite g ∘ e))) (·=true) -
      prob (experiment D V) (·=true)| ≤ (A.time:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  let D := trees (m) n A x
  have adm (a : Tree (CBCInput n (L)) (Block n)) (ha : (D.map (forward e)) a ≠ 0) : CBCAdmissible A.time a := by
    have mem := (PMF.mem_support_iff _ _).2 ha
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
    obtain ⟨ω,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    intro g
    change CBCPrefixFree (transcript g (forward e _)).2 ∧ (transcript g (forward e _)).2.length ≤ A.time
    rw [forward_trace]
    refine ⟨?_,?_⟩
    · intro u hu v hv ne pref
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact pf i j (fun eq => ne (congrArg e eq)) pref
    · simp only [List.length_map]
      rw [←HashComposeTrace.erases];simpa using clock (codec m n) A x ω (g ∘ e)
  have b := CBCSharpAdaptive.adaptive n A.time (L) _ adm
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  have real : cbcRealSuccess n (L) (D.map (forward e)) =
      prob (experiment D (U.map (fun g => cbcMacFinite g ∘ e))) (·=true) := by
    change _ = prob (experiment D _) _
    have transport := forward_real e (U.map cbcMacFinite) D
    simp only [PMF.map_comp,Function.comp_def] at transport
    calc _ = prob (experiment (D.map (forward e)) (U.map cbcMacFinite)) (·=true) := by
           rw [experiment,PMF.bind_map,CarterWegman.prob_true];rfl
         _ = _ := congrArg (fun d : PMF Bool => prob d (·=true)) transport
  have ideal : cbcIdealSuccess n (L) (D.map (forward e)) =
      prob (experiment D (Probability.PMF.uniformOfFintype (Block (m) → Block n))) (·=true) := by
    rw [←forward_ideal e D,experiment,CarterWegman.prob_true]
    rfl
  rw [real,ideal] at b
  exact b

end Foundations.CBCEncodedInputs
