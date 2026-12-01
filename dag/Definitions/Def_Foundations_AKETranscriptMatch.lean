import Definitions.Def_Foundations_AKEOnePartner

/-! # Public partnering for AKE2, AKE3 and AKE4
Boneh–Shoup, Theorems 21.2–21.4. AKE2 tests just the first flight when
classifying a responder. AKE3 compares both directions while discarding
signature bytes. AKE4 compares both encrypted flows byte for byte.
-/
namespace Foundations.AKETranscriptMatch
open SigabaNeo Cslib AKEPartner

structure Flight where
  first : W
  second : W
  deriving DecidableEq

def ake2 (pk idP c idQ : W) : Flight := ⟨encodeTuple [pk,idP],encodeTuple [c,idQ]⟩
def ake3 (pk idP c idQ : W) : Flight := ⟨encodeTuple [pk,idP],encodeTuple [c,idQ]⟩
def ake4 (pk c c₁ : W) : Flight := ⟨pk,encodeTuple [c,c₁]⟩

abbrev Row := ℕ × Flight
def other (rows : List Row) (flight : Flight) : Class :=
  match rows.find? (fun row => row.2==flight) with
  | some row => connected row.1
  | none => vulnerable

def ake2Right (leftFirst : List W) (flight : Flight) : Class :=
  if flight.first∈leftFirst then fresh else vulnerable

def threeFlowLeft (rightSeen : List Row) (flight : Flight) : Class :=
  if rightSeen.any (fun row => row.2==flight) then fresh else vulnerable

theorem two_flow (leftFirst : List W) (rightSeen : List Row) (i : ℕ) (f : Flight)
    (h : f.first∈leftFirst) :
    ake2Right leftFirst f=fresh ∧ other ((i,f)::rightSeen) f=connected i := by
  simp [ake2Right,other,h]

theorem three_flow (leftSeen rightSeen : List Row) (i j : ℕ) (f : Flight) :
    threeFlowLeft ((j,f)::rightSeen) f=fresh ∧ other ((i,f)::leftSeen) f=connected i := by
  simp [threeFlowLeft,other]

theorem exact_ciphertexts (pk c c₁ pk' c' c₁' : W) :
    ake4 pk c c₁=ake4 pk' c' c₁' ↔ pk=pk' ∧ c=c' ∧ c₁=c₁' := by
  constructor
  · intro h
    have a := congrArg Flight.first h
    have b := encodeTuple_injective (congrArg Flight.second h)
    exact ⟨a,(List.cons.inj b).1,(List.cons.inj (List.cons.inj b).2).1⟩
  · rintro ⟨rfl,rfl,rfl⟩;rfl

end Foundations.AKETranscriptMatch
