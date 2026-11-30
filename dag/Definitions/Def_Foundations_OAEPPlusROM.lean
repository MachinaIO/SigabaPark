import Definitions.Def_Foundations_OAEPGuardedGame
/-! # The OAEP+ and SAEP+ masking transforms
OAEP+ uses the three functions of equations (19)–(22) of Shoup,
"OAEP Reconsidered". SAEP+ uses the two functions of Figure 1 of Boneh,
"Simplified OAEP for the RSA and Rabin Functions". Distinct two-bit
prefixes separate the hash functions in the common ROM table. -/
namespace Foundations.OAEPPlusROM
open Cslib SigabaNeo ROM OAEPGuardedGame
structure Widths where
  msg : ℕ
  seed : ℕ
  tag : ℕ

def params (w : Widths) : ROM.Params :=
  ⟨2+w.msg+w.seed+w.tag,w.msg+w.seed+w.tag⟩

noncomputable def call (w : Widths) (a b : Bool) (width : ℕ) (input : Word) : ROM.Game Word :=
  OAEPMaskingROM.call (params w) a width (b::input)

def oaep (G H T : Word → Word) (m r : Word) : Word × Word :=
  let s := OTP.xorWord m (G r) ++ T (r++m)
  (s,OTP.xorWord r (H s))

def readOAEP (n : ℕ) (G H T : Word → Word) (s t : Word) : Option Word :=
  let r := OTP.xorWord t (H s)
  let m := OTP.xorWord (s.take n) (G r)
  if s.drop n=T (r++m) then some m else none

theorem oaep_inverse (G H T : Word → Word) (m r : Word) :
    readOAEP m.length G H T (oaep G H T m r).1 (oaep G H T m r).2=some m := by
  have len : (OTP.xorWord m (G r)).length=m.length := by simp
  have left : (OTP.xorWord m (G r) ++ T (r++m)).take m.length=OTP.xorWord m (G r) := by
    rw [←len]; simp
  have right : (OTP.xorWord m (G r) ++ T (r++m)).drop m.length=T (r++m) := by
    rw [←len]; simp
  simp [oaep,readOAEP,OTP.xorWord_xorWord_right,left,right]

def saep (H G : Word → Word) (m r : Word) : Word × Word :=
  (OTP.xorWord (m ++ G (m++r)) (H r),r)

def readSAEP (n : ℕ) (H G : Word → Word) (s r : Word) : Option Word :=
  let u := OTP.xorWord s (H r)
  if u.drop n=G (u.take n++r) then some (u.take n) else none

theorem saep_inverse (H G : Word → Word) (m r : Word) :
    readSAEP m.length H G (saep H G m r).1 (saep H G m r).2=some m := by
  simp [saep,readSAEP,OTP.xorWord_xorWord_right]

noncomputable def pad (w : Widths) (m r : Word) : ROM.Game Word := do
  let mask ← call w false false w.msg r
  let tag ← call w false true w.tag (r++m)
  let s := OTP.xorWord m mask ++ tag
  let h ← call w true false w.seed s
  return s ++ OTP.xorWord r h

noncomputable def unpad (w : Widths) (x : Word) : ROM.Game (Option Word) := do
  if x.length≠w.msg+w.tag+w.seed then return none
  let s := x.take (w.msg+w.tag)
  let h ← call w true false w.seed s
  let r := OTP.xorWord (x.drop (w.msg+w.tag)) h
  let mask ← call w false false w.msg r
  let m := OTP.xorWord (s.take w.msg) mask
  let tag ← call w false true w.tag (r++m)
  return if s.drop w.msg=tag then some m else none

noncomputable def saepPad (w : Widths) (m r : Word) : ROM.Game Word := do
  let tag ← call w false true w.tag (m++r)
  let h ← call w false false (w.msg+w.tag) r
  return OTP.xorWord (m++tag) h ++ r

noncomputable def saepUnpad (w : Widths) (x : Word) : ROM.Game (Option Word) := do
  if x.length≠w.msg+w.tag+w.seed then return none
  let r := x.drop (w.msg+w.tag)
  let h ← call w false false (w.msg+w.tag) r
  let u := OTP.xorWord (x.take (w.msg+w.tag)) h
  let m := u.take w.msg
  let tag ← call w false true w.tag (m++r)
  return if u.drop w.msg=tag then some m else none

noncomputable def game (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :=
  (TDF.keyGen D.t D.impl).bind fun k =>
    let enc := fun m => do
      let r ← StateT.lift (uniformWord w.seed)
      let x ← pad w m r
      StateT.lift (TDF.eval D.t D.impl k.1 x)
    let dec := fun y => do
      let x ← StateT.lift (TDF.invert D.t D.impl k.2 y)
      let v ← StateT.lift (TDF.eval D.t D.impl k.1 x)
      if v=y then unpad w x else pure none
    ROM.runAdversary (params w) A (scheme (fun m => decide (m.length=w.msg)) enc dec b)
      (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]) ([],ROM.empty)

open scoped NNReal

def Security : Prop := ∀ (w : ℕ → Widths) (D : ℕ → Trapdoor),
  (∀ n,TDF.Correct (D n).t (D n).impl ∧
    ∀ k∈(TDF.keyGen (D n).t (D n).impl).support,
      TDF.samp (D n).t (D n).impl k.1=uniformWord ((w n).msg+(w n).tag+(w n).seed)) →
  poly (fun n => (w n).msg+(w n).seed+(w n).tag+(D n).t.secBits+TDF.cost (D n).impl) →
  Crypto.Negligible (fun n => ((2:ℝ≥0)^(w n).seed)⁻¹) →
  Crypto.Negligible (fun n => ((2:ℝ≥0)^(w n).tag)⁻¹) →
  (∀ B : ℕ → Machine,poly (fun n => (B n).cost) → Crypto.Negligible
    (fun n => Real.toNNReal (TDF.owAdv (D n).t (D n).impl (B n)))) →
  ∀ A : ℕ → Machine 3,poly (fun n => (A n).cost) → Crypto.Negligible
    (fun n => Real.toNNReal |outputsOne (game (w n) (D n) (A n) false)-
      outputsOne (game (w n) (D n) (A n) true)|)

end Foundations.OAEPPlusROM
