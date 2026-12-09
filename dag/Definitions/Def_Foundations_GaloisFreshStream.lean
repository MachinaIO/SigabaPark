import Definitions.Def_Foundations_GaloisSingleTable

/-! Uniformity of a nonwrapping CTR row and its full GCM tag at a fresh
96-bit nonce, including a message ending inside a 16-byte block. -/
namespace Foundations.GaloisFreshStream
open Cslib SigabaNeo GaloisCounter GaloisLengths GaloisAdaptiveDomains GaloisPolynomial GaloisConcreteEncoding Probability.PMF
abbrev Pads := Index → R
abbrev Row := Pads × R

def offset (n : ℕ) (h : (n+15)/16 ≤ 2^32-2) (i : Fin n) : Index × Fin 16 :=
  (⟨i.val/16,by have := i.isLt;omega⟩,⟨i.val%16,by omega⟩)
theorem injective (n : ℕ) (h : (n+15)/16 ≤ 2^32-2) : Function.Injective (offset n h) := by
  intro i j e
  have a := congrArg (fun z : Index × Fin 16 => z.1.val) e
  have b := congrArg (fun z : Index × Fin 16 => z.2.val) e
  simp only [offset] at a b
  exact Fin.ext (by omega)

noncomputable def expand : Pads ≃ (Index × Fin 16 → GaloisLengths.Byte) :=
  (Equiv.arrowCongr (Equiv.refl Index) block.symm).trans (Equiv.curry Index (Fin 16) GaloisLengths.Byte).symm

noncomputable def extract (p : Packet) (r : Pads) := expand r ∘ offset p.val.ct.length p.property
theorem uniform (p : Packet) : (uniformOfFintype Pads).map (extract p) = uniformOfFintype (Fin p.val.ct.length → GaloisLengths.Byte) := by
  rw [← uniformOfFintype_map_comp (R:=GaloisLengths.Byte) (injective _ p.property),
    ← uniformOfFintype_map_equiv expand,PMF.map_comp]
  rfl

def xorAt (xs : List GaloisLengths.Byte) (v : Fin xs.length → GaloisLengths.Byte) :=
  fun i : Fin xs.length => xorB (v i) (xs[i])
theorem invol (xs : List GaloisLengths.Byte) : Function.Involutive (xorAt xs) := by
  intro v
  funext i
  exact xorB_cancel .. 

def pack (x : Input) (v : Fin x.ct.length → GaloisLengths.Byte) : Input :=
  ⟨x.ad,List.ofFn v,x.adBound,by simpa using x.ctBound⟩
noncomputable def ciphertext (p : Packet) (r : Pads) := pack p.val (xorAt p.val.ct (extract p r))
noncomputable def answer (h : R) (p : Packet) (r : Row) :=
  let ct := ciphertext p r.1
  (ct,GaloisNonceIntegrity.hash h ct+r.2)

noncomputable def uniformAnswer (p : Packet) :=
  (uniformOfFintype (Fin p.val.ct.length → GaloisLengths.Byte)).bind fun v =>
    (uniformOfFintype R).map (pack p.val v,·)

theorem fresh (h : R) (p : Packet) : (uniformOfFintype Row).map (answer h p) = uniformAnswer p := by
  have pad : (uniformOfFintype Pads).map (fun r => xorAt p.val.ct (extract p r)) =
      uniformOfFintype (Fin p.val.ct.length → GaloisLengths.Byte) := by
    rw [← uniformOfFintype_map_equiv (invol p.val.ct).toPerm,← uniform p,PMF.map_comp]
    rfl
  unfold uniformAnswer
  rw [← pad,← uniformOfFintype_prod Pads R,PMF.map_bind,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.map_comp]
  unfold answer ciphertext
  let ct := pack p.val (xorAt p.val.ct (extract p r))
  change (uniformOfFintype R).map (fun x => (ct,GaloisNonceIntegrity.hash h ct+x)) =
    (uniformOfFintype R).map (fun x => (ct,x))
  simp only [← PMF.bind_pure_comp,Function.comp_def]
  exact uniformOfFintype_bind_add_left (GaloisNonceIntegrity.hash h ct) (fun x => PMF.pure (ct,x))

noncomputable def publicLaw (ad : List GaloisLengths.Byte) (ha : ad.length < 2^64) (n : ℕ) (hn : n<2^64) :=
  (uniformOfFintype (Fin n → GaloisLengths.Byte)).bind fun v =>
    (uniformOfFintype R).map fun t => ((⟨ad,List.ofFn v,ha,by simpa using hn⟩ : Input),t)

theorem same (p q : Packet) (ad : p.val.ad=q.val.ad) (length : p.val.ct.length=q.val.ct.length) :
    uniformAnswer p=uniformAnswer q := by
  change publicLaw _ p.val.adBound _ p.val.ctBound=publicLaw _ q.val.adBound _ q.val.ctBound
  congr 1

theorem payload (f : Addr → R) (n : Nonce) (p : Packet) :
    transform block f n p.val = ciphertext p (fun i => f (addr n i.val)) := by
  unfold ciphertext pack transform
  congr 1
  apply congrArg List.ofFn
  funext i
  have hi : i.val/16 < (p.val.ct.length+15)/16 := by have := i.isLt;omega
  simp only [stream,payloadCalls,crypt,transform,ciphertext,pack,xorAt,extract,expand,offset,
      List.map_ofFn,List.getElem?_ofFn,hi,dif_pos,Option.getD_some,Function.comp_def]
  exact congrArg BitVec.toFin (BitVec.xor_comm _ _)

end Foundations.GaloisFreshStream
