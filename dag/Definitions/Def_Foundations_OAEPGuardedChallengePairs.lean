import Definitions.Def_Foundations_OAEPGuardedSearch
/-! # Which challenge mask bindings can explain a fresh guarded ciphertext
A matching seed and right-mask entry from the same issued ciphertext
reconstruct that ciphertext exactly. After excluding replays, any match
using issued bindings must involve a public entry or two distinct
issued pairs. This distinction is needed for guarded OAEP, where two
different mask ports enter each decryption candidate. -/
namespace Foundations.OAEPGuardedChallengePairs
open ROM OAEPTranscriptInverse OAEPGuardedSearch

def candidate (h z : ℕ) (H : Word → Word) (r v : Word) := oaep h z v (OTP.xorWord r (H v))
def images (h z : ℕ) (H F : Word → Word) (issued : List (Word × Word)) :=
  issued.map (fun c => F (candidate h z H c.1 c.2))

theorem reconstructed (h z : ℕ) (H W : Word → Word) (r d : Word) :
    candidate h z H r (OTP.xorWord d (W r)) = OAEPData.word h z (OAEPMaskingROM.mask H W r d) := rfl

theorem partition (h z : ℕ) (H F : Word → Word) (seeds rights : List Word)
    (issued : List (Word × Word)) (y x : Word)
    (found : x∈candidates h z (seeds++issued.map Prod.fst) (rights++issued.map Prod.snd) H)
    (image : F x=y) (fresh : y∉images h z H F issued) :
    ∃ r v,r.length=h ∧ v.length=z ∧ candidate h z H r v=x ∧
      ((r∈seeds ∧ v∈rights) ∨ (r∈seeds ∧ ∃ c∈issued,c.2=v) ∨
       (v∈rights ∧ ∃ c∈issued,c.1=r) ∨ ∃ a∈issued,∃ b∈issued,a≠b ∧ a.1=r ∧ b.2=v) := by
  obtain ⟨vh,hm,hpair⟩ := List.mem_flatMap.mp found
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hpair
  obtain ⟨memR,lr⟩ := List.mem_filter.mp hr
  obtain ⟨memV,lv⟩ := List.mem_filter.mp hv
  refine ⟨r,v,of_decide_eq_true lr,of_decide_eq_true lv,eq,?_⟩
  rcases List.mem_append.mp memR with publicR|fromR <;> rcases List.mem_append.mp memV with publicV|fromV
  · exact Or.inl ⟨publicR,publicV⟩
  · exact Or.inr (Or.inl ⟨publicR,List.mem_map.mp fromV⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨publicV,List.mem_map.mp fromR⟩))
  · obtain ⟨a,ha,ar⟩ := List.mem_map.mp fromR
    obtain ⟨b,hb,bv⟩ := List.mem_map.mp fromV
    refine Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,?_,ar,bv⟩))
    rintro rfl
    apply fresh
    apply List.mem_map.mpr
    refine ⟨a,ha,?_⟩
    change F (candidate h z H a.1 a.2)=y
    rw [ar,bv,show candidate h z H r v=x from eq,image]

theorem single (h z : ℕ) (H F : Word → Word) (seeds rights : List Word)
    (challenge : Word × Word) (y x : Word)
    (found : x∈candidates h z (seeds++[challenge.1]) (rights++[challenge.2]) H)
    (image : F x=y) (fresh : y≠F (candidate h z H challenge.1 challenge.2)) :
    ∃ r v,candidate h z H r v=x ∧ (r∈seeds ∨ v∈rights) := by
  obtain ⟨r,v,_,_,eq,how⟩ := partition h z H F seeds rights [challenge] y x found image
    (by simpa [images] using fresh)
  refine ⟨r,v,eq,?_⟩
  rcases how with a|a|a|⟨a,ha,b,hb,ne,_,_⟩
  · exact Or.inl a.1
  · exact Or.inl a.1
  · exact Or.inr a.1
  · simp_all
end Foundations.OAEPGuardedChallengePairs
