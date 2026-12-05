import Definitions.Def_Foundations_OAEPOriginalCompletion

/-! A bounded checksum table restricted to the actual read addresses.
Recording a read installs exactly that coordinate, including on a replay.
For an admissible ledger the sparse decryption port is computed by public
re-encryption of the public log. -/
namespace Foundations.OAEPExposureLedger
open SigabaNeo Cslib ROM OAEPPlusROM OAEPChecksumClient OAEPCheckCommands OAEPChecksumSearch
open OAEPChecksumDecryptionLaw OAEPHonestChecks OAEPPlantedReplay
abbrev Table (w : Widths) := X w → R w
def masked (w : Widths) (t : Table w) (reads : List Word) : K w :=
  fun x => if OAEPBoundedEager.code _ x ∈ reads then some (t x) else none

theorem insert (w : Widths) (t : Table w) (reads : List Word) (x : X w) :
    masked w t (OAEPBoundedEager.code _ x::reads)=Function.update (masked w t reads) x (some (t x)) := by
  funext y
  by_cases h : y=x
  · subst y;simp [masked]
  · have ne := (OAEPBoundedEager.code _).injective.ne h
    simp [masked,h,ne,Function.update_of_ne]

def checksum (w : Widths) (t : Table w) (s : Word) : Word :=
  if fit : (false::true::s).length≤(params w).maxInput then
    tag w (t (OAEPBoundedEager.key _ (false::true::s) fit)) else List.replicate w.tag false

theorem width (w : Widths) (t : Table w) (s : Word) : (checksum w t s).length=w.tag := by
  unfold checksum;split
  · unfold tag;rw [List.length_take,List.length_ofFn];apply Nat.min_eq_left;dsimp [params];omega
  · simp

theorem lookup_masked (sa : Bool) (w : Widths) (t : Table w) (reads : List Word)
    (r m : Word) (hr : r.length=w.seed) (hm : m.length=w.msg) :
    lookup w (masked w t reads) (key sa r m)=
      if key sa r m∈reads then some (checksum w t (if sa then m++r else r++m)) else none := by
  have fit : (key sa r m).length≤(params w).maxInput := by cases sa <;> simp [key,params,hr,hm] <;> omega
  by_cases known : key sa r m∈reads <;> simp [lookup,masked,fit,OAEPBoundedEager.code_key,known,checksum,
    show false::true::(if sa then m++r else r++m)=key sa r m from rfl]

theorem decryption (sa : Bool) (w : Widths) (t : Table w) (G H F I : Word → Word)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (issued : Issued) (ok : ∀ rm∈issued,rm.1.length=w.seed ∧ rm.2.length=w.msg)
    (log : List Word) (y : Word) :
    let T := checksum w t
    let seen := images sa G H T F issued
    let k := masked w t (checks sa issued++log)
    eval (FOFalsePositive.lazy (coins w) (commit w) (fun c : Claim w => c.map Prod.fst) none) k
      (dec sa w G H F I y seen) =
      PMF.pure ((if y∈seen then [] else PKE.encResult (search sa w G H T F log y)),seen,k) := by
  intro T seen k
  by_cases replay : y∈seen
  · simp [dec,replay,eval]
  · rw [if_neg replay]
    exact public_dec sa w G H T F I (width w t) inv issued ok log y k replay (lookup_masked sa w t _)
end Foundations.OAEPExposureLedger
