import Definitions.Def_Foundations_GaloisLengths

/-! The fixed 96-bit nonce branch of §9.7. Evaluate the block primitive once
per payload block. The two reserved calls supply the polynomial key and tag
mask. The checks below make the maximum nonwrapping payload count explicit. -/
namespace Foundations.GaloisCounter
open GaloisLengths
abbrev Nonce := Fin (2^96)
abbrev Counter := Fin (2^32)
abbrev Addr := Nonce × Counter
def reserved : Addr := (0,0)
def mask (N : Nonce) : Addr := (N,1)
def addr (N : Nonce) (j : ℕ) : Addr := (N,⟨(j+2) % 2^32,Nat.mod_lt _ (by decide)⟩)
def payloadCalls (N : Nonce) (b : ℕ) := List.ofFn fun j : Fin b => addr N j.val
def calls (N : Nonce) (b : ℕ) := reserved :: mask N :: payloadCalls N b

theorem count (N : Nonce) (b : ℕ) : (calls N b).length = b+2 := by
  simp [calls,payloadCalls]

theorem separated (N : Nonce) (b : ℕ) (h : b ≤ 2^32-2) : (calls N b).Nodup := by
  have small (j : Fin b) : j.val+2 < 2^32 := by have := j.isLt; omega
  have val (j : Fin b) : (addr N j.val).2.val = j.val+2 := Nat.mod_eq_of_lt (small j)
  have inj : Function.Injective (fun j : Fin b => addr N j.val) := by
    intro i j e
    have he := congrArg (fun a : Addr => a.2.val) e
    rw [val,val] at he; exact Fin.ext (by omega)
  simp only [calls,List.nodup_cons,List.mem_cons,payloadCalls,List.mem_ofFn,
    List.nodup_ofFn_ofInjective inj,and_true,not_or,not_exists]
  have hmask : reserved ≠ mask N := fun h => (by decide : (0:Counter) ≠ 1) (congrArg Prod.snd h)
  refine ⟨⟨hmask,?_⟩,?_⟩ <;> intro j he <;>
    have he' := congrArg (fun a : Addr => a.2.val) he <;> rw [val] at he' <;>
    simp [mask,reserved] at he'

theorem different_nonces {N N' : Nonce} (h : N ≠ N') (j l : ℕ) : addr N j ≠ addr N' l := by
  intro he; exact h (congrArg Prod.fst he)

variable {F : Type} [Field F] [DecidableEq F]
def xorB (a b : Byte) : Byte := (BitVec.ofFin a ^^^ BitVec.ofFin b : BitVec 8).toFin
theorem xorB_cancel (a b : Byte) : xorB (xorB a b) b = a := by
  have h : (BitVec.ofFin a ^^^ BitVec.ofFin b ^^^ BitVec.ofFin b : BitVec 8) = BitVec.ofFin a := by
    rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  exact congrArg BitVec.toFin h

def crypt (pad : ℕ → Byte) (m : List Byte) := List.ofFn (fun i : Fin m.length => xorB (m[i]) (pad i.val))
theorem crypt_length (p : ℕ → Byte) (m : List Byte) : (crypt p m).length = m.length := List.length_ofFn
theorem crypt_cancel (p : ℕ → Byte) (m : List Byte) : crypt p (crypt p m) = m := by
  apply List.ext_getElem
  · simp [crypt_length]
  · intro i hi hj; simp [crypt,xorB_cancel]

def stream (block : Block ≃ F) (f : Addr → F) (N : Nonce) (n : ℕ) : ℕ → Byte :=
  let pads := (payloadCalls N ((n+15)/16)).map (fun a => block.symm (f a))
  fun i => (pads[i/16]?.getD (fun _ => 0)) ⟨i%16,by omega⟩

def transform (block : Block ≃ F) (f : Addr → F) (N : Nonce) (x : Input) : Input :=
  ⟨x.ad,crypt (stream block f N x.ct.length) x.ct,x.adBound,by simpa [crypt_length] using x.ctBound⟩

theorem transform_cancel (block : Block ≃ F) (f : Addr → F) (N : Nonce) (x : Input) :
    transform block f N (transform block f N x) = x := by
  cases x; simp [transform,crypt_length,crypt_cancel]

noncomputable def auth (block : Block ≃ F) (tag : (Length × Length) ↪ F)
    (f : Addr → F) (N : Nonce) (c : Input) := digest block.toEmbedding tag (f reserved) c + f (mask N)

noncomputable def encrypt (block : Block ≃ F) (tag : (Length × Length) ↪ F)
    (f : Addr → F) (N : Nonce) (x : Input) : Input × F :=
  let c := transform block f N x
  (c,auth block tag f N c)

noncomputable def decrypt (block : Block ≃ F) (tag : (Length × Length) ↪ F)
    (f : Addr → F) (N : Nonce) (y : Input × F) : Option Input :=
  if y.2 = auth block tag f N y.1 then some (transform block f N y.1) else none

theorem correct (block : Block ≃ F) (tag : (Length × Length) ↪ F) (f : Addr → F) (N : Nonce) (x : Input) :
    decrypt block tag f N (encrypt block tag f N x) = some x := by
  simp [encrypt,decrypt,transform_cancel]

end Foundations.GaloisCounter
