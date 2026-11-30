import Definitions.Def_Foundations_CBCOracleTagLaw
import Definitions.Def_Foundations_CBCKeyedBlocks
import Definitions.Def_Foundations_CBCSharpReduction

/-! # Embed exact-length binary inputs into equal-length, prefix-free CBC queries -/
namespace Foundations.CBCFixedInputs
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion

def raw {n : ℕ} (g : Block n → Block n) (x : List Bool) := PRF.funWord (g (PRF.wordFun n x))
def parts {n L : ℕ} (hn : 0<n) (a : Block (n*(L+1))) := ANSIRawMachine.chunk n hn (PRF.funWord a)
theorem info {n L : ℕ} (hn : 0<n) (a : Block (n*(L+1))) :
    (parts hn a).flatten=PRF.funWord a ∧ (∀ b ∈ parts hn a,b.length=n) ∧ (parts hn a).length=L+1 := by
  have ⟨h,w,c⟩ := ANSIRawMachine.chunks n hn (PRF.funWord a) ⟨L+1,PRF.funWord_length _⟩
  exact ⟨h,w,by simpa [parts,PRF.funWord_length,Nat.mul_div_cancel_left _ hn] using c⟩

def input {n L : ℕ} (hn : 0<n) (a : Block (n*(L+1))) : CBCInput n (L+1) :=
  ⟨Fin.last L,fun i => PRF.wordFun n ((parts hn a).get (i.cast (info hn a).2.2.symm))⟩

theorem words {n L : ℕ} (hn : 0<n) (a : Block (n*(L+1))) :
    (cbcInputBlocks (input hn a)).map PRF.funWord = parts hn a := by
  apply List.ext_getElem
  · simp [input,(info hn a).2.2]
  · intro i hi hj
    simp only [List.getElem_map,cbcInputBlocks,input,List.getElem_ofFn]
    have h := (info hn a).2.1 _ (List.getElem_mem hj)
    change PRF.funWord (PRF.wordFun n ((parts hn a)[i]))=(parts hn a)[i]
    exact (congrArg (fun j => PRF.funWord (PRF.wordFun j ((parts hn a)[i]))) h.symm).trans (PRF.funWord_wordFun _)

def embed {n L : ℕ} (hn : 0<n) : Block (n*(L+1)) ↪ CBCInput n (L+1) :=
  ⟨input hn,fun {a b} eq => by
    have h := congrArg (fun x : CBCInput n (L+1) => ((cbcInputBlocks x).map PRF.funWord).flatten) eq
    simp only [words,(info hn a).1,(info hn b).1] at h
    simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun (n*(L+1))) h⟩

theorem uniform_answer {n L : ℕ} (hn : 0<n) (f : Block n → Block n) (a : Block (n*(L+1))) :
    CBCOracleTagLaw.answer n (L+1) hn (raw f) (PRF.funWord a)=PRF.funWord (cbcMacFinite f (input hn a)) := by
  have zero : PRF.funWord (0 : Block n)=List.replicate n false := by
    apply List.ext_getElem <;> simp [PRF.funWord] <;> intros <;> rfl
  have h := CBCKeyedBlocks.digest n f 0 (cbcInputBlocks (input hn a))
  rw [CBCOracleTagLaw.answer,if_pos (PRF.funWord_length _)]
  rw [words,zero] at h
  exact h

theorem admissible {n L : ℕ} (hn : 0<n) (a : Tree (Block (n*(L+1))) (Block n)) (Q : ℕ)
    (lim : ∀ g,(transcript g a).2.length ≤ Q) :
    CBCAdmissible Q (forward (embed hn) a) := by
  intro f
  change CBCPrefixFree (transcript f (forward (embed hn) a)).2 ∧ (transcript f (forward (embed hn) a)).2.length ≤ Q
  rw [forward_trace]
  refine ⟨?_,by simpa using lim (f ∘ embed hn)⟩
  intro x hx y hy ne pref
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  have eq := pref.eq_of_length (by rw [length_cbcInputBlocks,length_cbcInputBlocks];rfl)
  apply ne
  change input hn u=input hn v
  apply congrArg (Sigma.mk (Fin.last L))
  exact List.ofFn_injective eq

end Foundations.CBCFixedInputs
