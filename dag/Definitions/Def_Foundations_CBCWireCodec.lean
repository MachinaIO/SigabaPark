import Definitions.Def_Foundations_CBCBranchPaths

/-! # The raw positive-block CBC interface, Boneh–Shoup Theorem 6.3, p. 226
Only nonempty, aligned inputs of at most L blocks decode. The codec describes
the probability experiment; the length test in the reduction runs on tapes. -/
namespace Foundations.CBCWireCodec
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCEncodedInputs (wire width)
theorem recover {n L : ℕ} (hn : 0<n) (a : CBCInput n L) :
    (ANSIRawMachine.chunk n hn (wire a)).map (PRF.wordFun n)=cbcInputBlocks a := by
  have strip (xs : List (Block n)) : ANSIRawMachine.chunk n hn (xs.map PRF.funWord).flatten=xs.map PRF.funWord := by
    induction xs with
    | nil => rw [ANSIRawMachine.chunk];simp
    | cons z xs ih =>
      have ne : PRF.funWord z≠[] := by intro h;have := PRF.funWord_length z;rw [h] at this;simp at this;omega
      simp only [List.map_cons,List.flatten_cons]
      rw [ANSIRawMachine.chunk,dif_neg (by simp [ne]),List.take_left' (PRF.funWord_length z),List.drop_left' (PRF.funWord_length z),ih]
  simp [wire,strip,List.map_map,Function.comp_def,PRF.wordFun_funWord]

theorem injective {n L : ℕ} (hn : 0<n) : Function.Injective (wire (n:=n) (L:=L)) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ h
  have same := congrArg (fun w => (ANSIRawMachine.chunk n hn w).map (PRF.wordFun n)) h
  rw [recover,recover] at same
  have len := congrArg List.length same
  simp only [length_cbcInputBlocks] at len
  have ij : i=j := Fin.ext (by omega)
  subst j
  exact congrArg (Sigma.mk i) (List.ofFn_injective same)

theorem exists_wire {n L : ℕ} (hn : 0<n) (q : W) :
    (∃ a : CBCInput n L,wire a=q) ↔ q≠[] ∧ CBCVariableGate.admits n L q.length := by
  constructor
  · rintro ⟨a,rfl⟩
    have nz : 0<(wire a).length := by rw [width];exact Nat.mul_pos hn (Nat.succ_pos _)
    exact ⟨List.ne_nil_of_length_pos nz,by rw [width];exact ⟨Nat.mul_le_mul_left _ a.1.isLt,dvd_mul_right ..⟩⟩
  · rintro ⟨ne,cap,⟨j,hj⟩⟩
    cases j with
    | zero => simp_all
    | succ j =>
      have lt : j<L := by rw [hj] at cap;exact Nat.le_of_mul_le_mul_left cap hn
      let v := CBCFixedInputs.input (L:=j) hn (PRF.wordFun (n*(j+1)) q)
      let a : CBCInput n L := ⟨⟨v.1.val,by change j<L;exact lt⟩,v.2⟩
      refine ⟨a,?_⟩
      change ((cbcInputBlocks v).map PRF.funWord).flatten=q
      rw [CBCFixedInputs.words,(CBCFixedInputs.info hn _).1,←hj,PRF.funWord_wordFun]

noncomputable def decode (n L : ℕ) (q : W) : Option (CBCInput n L) := by
  classical
  exact if h : ∃ a : CBCInput n L,wire a=q then some h.choose else none

noncomputable def codec (n L : ℕ) (hn : 0<n) : Codec (CBCInput n L) (Block n) where
  encodeQuery a := (0,wire a)
  decodeQuery q := decode n L q.2
  decodeQuery_eq_some_iff := by
    rintro ⟨o,w⟩ a
    obtain rfl : o=0 := Subsingleton.elim _ _
    simp only [decode,Prod.mk.injEq,true_and]
    split
    · next h =>
      simp only [Option.some.injEq]
      exact ⟨fun he => he ▸ h.choose_spec,fun he => injective hn (h.choose_spec.trans he.symm)⟩
    · next h => simp [show wire a≠w from fun he => h ⟨a,he⟩]
  encodeReply _ := ⟨PRF.funWord,fun _ _ h => by simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) h⟩
end Foundations.CBCWireCodec
