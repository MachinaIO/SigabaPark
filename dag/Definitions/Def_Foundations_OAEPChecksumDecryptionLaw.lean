import Definitions.Def_Foundations_OAEPChecksumClient

/-! # Decryption semantics of the adaptive checksum service
The eager test checks the canonical tag. In the sparse game a missing
address rejects, even if there were prior private attempts at the same
address. A cache covered by challenge and public reads gives exactly
trapdoor-free list search on every replay-eligible ciphertext. -/
namespace Foundations.OAEPChecksumDecryptionLaw
open SigabaNeo Cslib ROM OAEPPlusROM OAEPCheckCommands OAEPChecksumClient OAEPChecksumSearch
abbrev K (w : Widths) := FOFalsePositive.Cache (X w) (R w)

def lookup (w : Widths) (k : K w) (a : Word) : Option Word :=
  if h : a.length≤(params w).maxInput then (k (OAEPBoundedEager.key _ a h)).map (tag w) else none

def operands (sa : Bool) (w : Widths) (G H : Word → Word) (x : Word) :=
  let s := x.take (w.msg+w.tag)
  let t := x.drop (w.msg+w.tag)
  let r := if sa then t else OTP.xorWord t (H s)
  let u := if sa then OTP.xorWord s (G r) else OTP.xorWord (s.take w.msg) (G r)++s.drop w.msg
  (r,u.take w.msg,u.drop w.msg)

theorem lengths (sa : Bool) (w : Widths) (G H : Word → Word) (x : Word)
    (len : x.length=w.msg+w.tag+w.seed) :
    (operands sa w G H x).1.length=w.seed ∧ (operands sa w G H x).2.1.length=w.msg := by
  cases sa <;> simp [operands,len,List.length_take,List.length_drop] <;> omega

theorem parsed (sa : Bool) (w : Widths) (G H T : Word → Word) (x : Word)
    (len : x.length=w.msg+w.tag+w.seed) :
    let o := operands sa w G H x
    read sa w G H T x =
      (if o.2.2=T (if sa then o.2.1++o.1 else o.1++o.2.1) then some o.2.1 else none) := by
  cases sa
  · let s := x.take (w.msg+w.tag)
    let t := x.drop (w.msg+w.tag)
    let r := OTP.xorWord t (H s)
    let m := OTP.xorWord (s.take w.msg) (G r)
    have lm : m.length=w.msg := by simp [m,s,len]
    change (if s.drop w.msg=T (r++m) then some m else none)=
      (if (m++s.drop w.msg).drop w.msg=T (r++(m++s.drop w.msg).take w.msg) then some ((m++s.drop w.msg).take w.msg) else none)
    rw [List.drop_left' lm,List.take_left' lm]
  · rfl

theorem validate_law (w : Widths) (a t m : Word) (seen : List Word) (k : K w) :
    eval (FOFalsePositive.lazy (coins w) (commit w) (fun c : Claim w => c.map Prod.fst) none) k
      (validate w a t m seen) =
      PMF.pure (PKE.encResult (if lookup w k a=some t then some m else none),seen,k) := by
  classical
  by_cases h : a.length≤(params w).maxInput
  · cases hit : k (OAEPBoundedEager.key _ a h) <;>
      simp [validate,h,eval,FOFalsePositive.lazy,FOFalsePositive.check,attach,lookup,hit,commit]
  · simp [validate,h,eval,lookup]

theorem lazy_dec (sa : Bool) (w : Widths) (G H F I : Word → Word)
    (y : Word) (seen : List Word) (k : K w) (fresh : y∉seen) :
    eval (FOFalsePositive.lazy (coins w) (commit w) (fun c : Claim w => c.map Prod.fst) none) k
      (dec sa w G H F I y seen) = PMF.pure (PKE.encResult
        (if (I y).length=w.msg+w.tag+w.seed ∧ F (I y)=y then
          let o := operands sa w G H (I y)
          if lookup w k (key sa o.1 o.2.1)=some o.2.2 then some o.2.1 else none
         else none),seen,k) := by
  simp only [dec,fresh,ite_false]
  split
  · exact validate_law .. 
  · rfl

theorem public_dec (sa : Bool) (w : Widths) (G H T F I : Word → Word)
    (ht : ∀ k,(T k).length=w.tag) (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (issued : OAEPPlantedReplay.Issued) (ok : ∀ rm∈issued,rm.1.length=w.seed ∧ rm.2.length=w.msg)
    (log : List Word) (y : Word) (k : K w)
    (fresh : y∉OAEPPlantedReplay.images sa G H T F issued)
    (covers : ∀ r m : Word,r.length=w.seed → m.length=w.msg →
      lookup w k (key sa r m) =
        (if key sa r m∈OAEPPlantedReplay.checks sa issued++log then
          some (T (if sa then m++r else r++m)) else none)) :
    let seen := OAEPPlantedReplay.images sa G H T F issued
    eval (FOFalsePositive.lazy (coins w) (commit w) (fun c : Claim w => c.map Prod.fst) none) k
      (dec sa w G H F I y seen) = PMF.pure (PKE.encResult (search sa w G H T F log y),seen,k) := by
  dsimp only
  rw [lazy_dec _ _ _ _ _ _ _ _ _ fresh,← OAEPPlantedReplay.exposed sa w G H T F I ht inv issued ok log y fresh]
  unfold OAEPExposedDecryption.checked
  dsimp only
  by_cases legal : (I y).length=w.msg+w.tag+w.seed ∧ F (I y)=y
  · simp only [legal,ite_true]
    let o := operands sa w G H (I y)
    have lens := lengths sa w G H (I y) legal.1
    have eq : OAEPExposedDecryption.seed sa w H (I y)=o.1 := by cases sa <;> rfl
    rw [parsed sa w G H T (I y) legal.1,covers _ _ lens.1 lens.2]
    by_cases h : key sa o.1 o.2.1∈OAEPPlantedReplay.checks sa issued++log <;>
      by_cases t : o.2.2=T (if sa then o.2.1++o.1 else o.1++o.2.1) <;>
      simp only [←show o=operands sa w G H (I y) from rfl,eq,h,t,ite_true,ite_false,Option.some.injEq,reduceCtorEq,Option.bind_some,Option.bind_none] <;>
      simp_all only [eq_comm (a:=o.2.2),ite_true,ite_false,Option.bind_some,Option.bind_none] <;> simp [h] <;> simp_all only [List.mem_append,ite_true,ite_false]
  · simp [legal]
end Foundations.OAEPChecksumDecryptionLaw
