import Definitions.Def_Foundations_SAEPPlusRSA
/-! # Recovering a padded preimage from public hash transcripts
The reduction enumerates the public input/output pairs for the second
mask and all public seed queries. Its candidates are evaluated with the
public trapdoor function. Both OAEP layouts and the low-order seed
projection used by RSA-SAEP+ are kept in their specified wire order. -/
namespace Foundations.OAEPTranscriptInverse
open SigabaNeo ROM

def pairs (seeds : List Word) (masks : List (Word × Word)) (join : Word → Word → Word) :=
  masks.flatMap fun sr => seeds.map fun r => join sr.1 (OTP.xorWord r sr.2)

def search (F : Word → Word) (valid : Word → Bool) (c : Word) (candidates : List Word) :=
  candidates.find? fun x => valid x && decide (F x=c)

theorem correct (F I : Word → Word) (valid : Word → Bool)
    (inv : ∀ x,valid x=true → I (F x)=x) (c : Word) (cs : List Word) :
    ∀ x,search F valid c cs=some x → x=I c ∧ F x=c := by
  intro x hx
  have h := List.find?_some hx
  obtain ⟨v,eq⟩ : valid x=true ∧ F x=c := by simpa using h
  exact ⟨eq ▸ (inv x v).symm,eq⟩

theorem finds (F I : Word → Word) (valid : Word → Bool)
    (inv : ∀ x,valid x=true → I (F x)=x) (x : Word) (cs : List Word)
    (hv : valid x=true) (hx : x∈cs) : search F valid (F x) cs=some x := by
  cases h : search F valid (F x) cs with
  | none =>
    have no := List.find?_eq_none.mp h x hx
    simp [hv] at no
  | some y =>
    have eq := (correct F I valid inv (F x) cs y h).1
    rw [inv x hv] at eq
    rw [eq]

theorem mem (r s h : Word) (seeds : List Word) (masks : List (Word × Word))
    (join : Word → Word → Word) (hr : r∈seeds) (hh : (s,h)∈masks) :
    join s (OTP.xorWord r h)∈pairs seeds masks join := by
  exact List.mem_flatMap.mpr ⟨_,hh,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

theorem size (seeds : List Word) (masks : List (Word × Word)) (join : Word → Word → Word) :
    (pairs seeds masks join).length=masks.length*seeds.length := by
  induction masks with
  | nil => simp [pairs]
  | cons a l ih => simp [pairs,Nat.succ_mul,Nat.add_comm]

def oaep (h z : ℕ) (s t : Word) := OAEPData.word h z (t,s)
def plus (s t : Word) := s++t

/-- Exact decryption-simulation condition for the pair of masking ports.
Honest inversion on the formatted domain suffices for soundness. -/
theorem recover (F I : Word → Word) (valid : Word → Bool)
    (inv : ∀ x,valid x=true → I (F x)=x) (seeds : List Word) (masks : List (Word × Word))
    (join : Word → Word → Word) (r s h : Word) (hr : r∈seeds) (hh : (s,h)∈masks)
    (hv : valid (join s (OTP.xorWord r h))=true) :
    let x := join s (OTP.xorWord r h)
    search F valid (F x) (pairs seeds masks join)=some x :=
  finds F I valid inv _ _ hv (mem r s h seeds masks join hr hh)

theorem saep_seed (w : OAEPPlusROM.Widths) (s r : Word) (hs : s.length=w.msg+w.tag) :
    (s++r).drop (w.msg+w.tag)=r := by rw [←hs];simp

end Foundations.OAEPTranscriptInverse
