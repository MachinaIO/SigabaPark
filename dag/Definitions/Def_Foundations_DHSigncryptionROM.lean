import Definitions.Def_Foundations_ROMProgramming
import Definitions.Def_Foundations_ROMHashImpl
import Definitions.Def_Foundations_DLog
import Definitions.Def_Foundations_CPACipher
import Definitions.Def_Foundations_Signature

/-! # DH signcryption key derivation and the interactive DH challenge

Boneh–Shoup, Theorems 13.10 and 13.11, pp. 560–564. The static scheme encodes
three group elements and two identities. The forward-secure variant prefixes
the ephemeral public key and the ephemeral shared secret. Framing each field
keeps identities of different lengths unambiguous. The KDF machine receives the
encoded coordinate. The DH exponentiation and symmetric cipher calls lie outside
its cost. The one- and two-channel decision oracles implement the challenge tests
of Attack Game 13.7 and its receiver-only version. -/

namespace Foundations.DHSigncryptionROM
open SigabaNeo ROM DLog

def coordinate (ephemeral : Option (Word × Word)) (u v w ids idr : Word) : Word :=
  encodeTuple ((match ephemeral with | some (t,z) => [t,z] | none => []) ++ [u,v,w,ids,idr])

def shared (G : GroupDesc) (a b : ℕ) := G.elt (a*b % G.q)

theorem shared_comm (G : GroupDesc) (a b : ℕ) : shared G a b = shared G b a := by
  simp [shared,Nat.mul_comm]

open Classical in
noncomputable def test (G : GroupDesc) (exponent : ℕ) (query : Word) : Word :=
  match decodeArgs 2 query with
  | some [base,image] => encBit (decide (∃ j : G.Exp,
        G.elt j.val = base ∧ shared G j.val exponent = image))
  | _ => []

noncomputable def challenge {n : ℕ} (G : GroupDesc) (exponent : ℕ → ℕ → Fin n → ℕ)
    (A : Machine n) : PMF (Word × Word) := do
  let a ← G.expLaw
  let b ← G.expLaw
  let r ← A.runWith (fun q (s : Unit) => PMF.pure (test G (exponent a b q.1) q.2,s))
    (encodeTuple [G.elt a,G.elt b]) ()
  return (r.1,shared G a b)

def I2CDH (G : GroupDesc) (bits : ℕ) : Prop := ∀ A : Machine 2,
  WinBits bits A.cost (prob (challenge G (fun a b j => if j = 0 then a else b) A)
    (fun r => r.1 = r.2))

def ICDH (G : GroupDesc) (bits : ℕ) : Prop := ∀ A : Machine 1,
  WinBits bits A.cost (prob (challenge G (fun _ b _ => b) A) (fun r => r.1 = r.2))

/-- The fixed KDF program hashes the sender's or receiver's framed coordinate. -/
theorem keyLaw (h : ROM.Params) (x : Word) (valid : x.length ≤ h.maxInput)
    (s : State) (good : ROMHashImpl.Sized h s) :
    (ROMHashImpl.kdf h).out1 h 0 (ROMKDF.paramsWord h) [x] s = ROM.hash h false x s := by
  simpa [ROMHashImpl.kdf] using ROMHashImpl.eval_law ROMKDF.sig 0 (ROMKDF.paramsWord h) [x] h
    (ROMHashImpl.kdfCap h) rfl
    (by simp [ROMHashImpl.kdfCap,encodeTuple,Turing.MultiTapeTM.length_frame]; omega)
    (by simpa using valid) s good

theorem test_shared (G : GroupDesc) (inj : Function.Injective (fun j : G.Exp => G.elt j.val))
    (a : G.Exp) (b : ℕ) (z : Word) :
    test G b (encodeTuple [G.elt a.val,z]) = [true] ↔ z = shared G a.val b := by
  have dec := CPACipher.decodeArgs_encodeTuple [G.elt a.val,z]
  change decodeArgs 2 _ = _ at dec
  simp only [test,dec,encBit,List.cons.injEq,eq_self,and_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hz⟩
    have same := inj hj
    subst j
    exact hz.symm
  · rintro rfl
    exact ⟨a,rfl,rfl⟩

/-- Inspect each candidate field with the receiver-side decision oracle. -/
noncomputable def extract (G : GroupDesc) (u : Word) (b arity slot : ℕ) (log : List Word) :=
  (log.map (fun q => (decodeTuple arity q).getD slot [])).find?
    (fun z => test G b (encodeTuple [u,z]) == [true])

theorem extract_hit (G : GroupDesc) (inj : Function.Injective (fun j : G.Exp => G.elt j.val))
    (a : G.Exp) (b : ℕ) (pre post log : List Word)
    (hit : encodeTuple (pre ++ shared G a.val b :: post) ∈ log) :
    extract G (G.elt a.val) b (pre.length + 1 + post.length) pre.length log =
      some (shared G a.val b) := by
  let xs := pre ++ shared G a.val b :: post
  have arity : pre.length + 1 + post.length = xs.length := by simp [xs]; omega
  have mem : shared G a.val b ∈ log.map (fun q => (decodeTuple xs.length q).getD pre.length []) := by
    apply List.mem_map.mpr
    refine ⟨encodeTuple xs,hit,?_⟩
    rw [decodeTuple_encodeTuple]
    simp [xs,List.getD_eq_getElem?_getD]
  unfold extract
  rw [arity]
  generalize List.map _ log = words at mem ⊢
  induction words with
  | nil => simp at mem
  | cons z zs ih =>
    by_cases eq : z = shared G a.val b
    · subst z
      simp [List.find?,(test_shared G inj a b _).mpr rfl]
    · have no := (test_shared G inj a b z).not.mpr eq
      simp only [List.find?,beq_eq_false_iff_ne.mpr no]
      apply ih
      simpa [Ne.symm eq] using mem

end Foundations.DHSigncryptionROM
