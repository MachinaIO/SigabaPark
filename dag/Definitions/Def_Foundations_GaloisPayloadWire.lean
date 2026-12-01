import Definitions.Def_Foundations_GaloisStreamSeal
import Definitions.Def_Foundations_GaloisVariableRound

/-! Connect the bitwise CTR payload produced on tapes to the byte-level GCM encryption game. -/
namespace Foundations.GaloisPayloadWire
open SigabaNeo Cslib GaloisCounter GaloisLengths GaloisBlockQueries GaloisConcreteField GaloisConcreteEncoding
open GaloisSerializedDigest GaloisFreshStream GaloisAdaptiveDomains
abbrev W := List Bool
theorem xorFn (k : ℕ) (f g : Fin k → Bool) :
    OTP.xorWord (List.ofFn f) (List.ofFn g)=List.ofFn (fun i => xor (f i) (g i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ,OTP.xorWord_cons,List.headD_cons,List.tail_cons]
    simp [ih]
theorem one (a b : GaloisLengths.Byte) : OTP.xorWord (byteWord a) (byteWord b)=byteWord (xorB b a) := by
  unfold byteWord
  rw [xorFn]
  apply congrArg List.ofFn
  funext i
  simp only [bigEndian_bit]
  change _ = ((BitVec.ofFin b ^^^ BitVec.ofFin a : BitVec 8).toNat.testBit _)
  simp [BitVec.toNat_xor,BitVec.toNat_ofFin,Nat.testBit_xor,Bool.xor_comm]
theorem splitWord (a b c d : W) (len : a.length=b.length) :
    OTP.xorWord (a++c) (b++d)=OTP.xorWord a b++OTP.xorWord c d := by
  induction a generalizing b with
  | nil => obtain rfl : b=[] := List.length_eq_zero_iff.mp len.symm; rfl
  | cons x xs ih => cases b with
    | nil => simp at len
    | cons y ys => simp [ih ys (by simpa using len)]
theorem payload (xs ys : List GaloisLengths.Byte) (h : xs.length≤ys.length) :
    OTP.xorWord (bytes xs) (bytes ys)=bytes (List.zipWith (fun a b => xorB b a) xs ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih => cases ys with
    | nil => simp at h
    | cons b bs =>
      change OTP.xorWord (byteWord a++bytes as) (byteWord b++bytes bs)=byteWord (xorB b a)++_
      rw [splitWord _ _ _ _ (by simp [byteWord]),one,ih bs (by simpa using h)]
      rfl
def stream (L : ℕ) (f : ℕ → Bits) := (List.ofFn fun i : Fin L => PRF.funWord (f i.val)).flatten
def octet (f : ℕ → Bits) (i : ℕ) := (blockBits.symm (f (i/16))) ⟨i%16,by omega⟩
theorem serial (L : ℕ) (f : ℕ → Bits) :
    stream L f=bytes (List.ofFn (fun i : Fin (L*16) => octet f i.val)) := by
  let chunks := List.ofFn fun i : Fin L => List.ofFn (blockBits.symm (f i.val))
  have parts : bytes chunks.flatten=(chunks.map bytes).flatten := by
    induction chunks with
    | nil => rfl
    | cons b bs ih => simp only [List.flatten_cons,List.map_cons,bytes,List.flatMap_append] at *;rw [ih]
  have blocks (x : Bits) : PRF.funWord x=bytes (List.ofFn (blockBits.symm x)) := by
    simpa using block_bytes (blockBits.symm x)
  have words : stream L f=bytes chunks.flatten := by
    rw [parts];simp [stream,chunks,List.map_ofFn,Function.comp_def,blocks]
  rw [words,List.ofFn_mul]
  apply congrArg bytes
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have q : (i.val*16+j.val)/16=i.val := by have := j.isLt;omega
  have r : (i.val*16+j.val)%16=j.val := by have := j.isLt;omega
  simp [octet,q,r]
noncomputable def pads (f : ℕ → Bits) : Pads := fun i => bits.symm (f i.val)
theorem typed (L : ℕ) (p : Packet) (f : ℕ → Bits) (fits : (p.val.ct.length+15)/16≤L) :
    OTP.xorWord (bytes p.val.ct) (stream L f)=bytes (ciphertext p (pads f)).ct := by
  have lim : p.val.ct.length≤L*16 := by omega
  rw [serial,payload _ _ (by simpa using lim)]
  apply congrArg bytes
  apply List.ext_getElem
  · simp [ciphertext,pack,List.length_zipWith,Nat.min_eq_left lim]
  · intro i hi hj
    simp only [List.getElem_zipWith,List.getElem_ofFn,ciphertext,pack,xorAt]
    change xorB (octet f i) _ = xorB ((block.symm (bits.symm (f (i/16)))) _) _
    simp [octet,block,GaloisFreshStream.offset]
end Foundations.GaloisPayloadWire
