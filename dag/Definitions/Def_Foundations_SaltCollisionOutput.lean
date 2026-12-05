import Definitions.Def_Foundations_CramerShoup_Answer
import Definitions.Def_Foundations_SaltedRawSecurity

/-! # Recovering a collision candidate from an arbitrary raw forgery

The bounded two-field parser reconstructs the candidate pair and checks the
original encoding. This implements the native decoder's empty-field default,
including on a truncated or overlong frame. -/
namespace Foundations.SaltCollisionOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog CSM TDFExchange
open SaltedTargetRelay (W)
def route (b : ℕ) (first : Bool) : Move (cap b) :=
  (Move.copy 3 0).seq <|
  (Move.softRead 4 3 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 5 3 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 6 (if first then 4 else 5)).seq <|
  (Move.write 7 4 (by decide)).seq <| (Move.write 7 5 (by decide)).seq <|
  (Move.equal 0 7 8).seq (Move.choose 8 (Move.copy 1 6) (Move.clear 1))

noncomputable def field (first : Bool) (w : W) :=
  (decodeTuple 2 w).getD (if first then 0 else 1) []

theorem law (b : ℕ) (first : Bool) (w : W) (hw : w.length≤b) :
    (router (route b first).block).run w = PMF.pure (field first w) := by
  classical
  let x := (scan (cap b) w).1
  let y := (scan (cap b) (scan (cap b) w).2).1
  have h₁ := scan_length (cap b) w
  have h₂ := scan_length (cap b) (scan (cap b) w).2
  have sem : (router (route b first).block).run w =
      PMF.pure (if w=encodeTuple [x,y] then (if first then x else y) else []) := by
    rw [run_move]
    · cases first <;> simp [route,Move.seq,Move.softRead,Move.write,Move.copy,Move.equal,Move.clear,Move.choose,
        inputStore,x,y,encodeTuple_cons,encodeTuple_nil,hd] <;> split_ifs <;> rfl
    · unfold cap;omega
    · cases first <;> simp [route,Move.seq,Move.softRead,Move.write,Move.copy,Move.equal,Move.clear,Move.choose,
        inputStore] <;> unfold cap at * <;> omega
  rw [sem]
  by_cases valid : ∃ a c : W,w=encodeTuple [a,c]
  · obtain ⟨a,c,rfl⟩ := valid
    have len := hw
    simp only [PRFMAC.length_two] at len
    have ha : a.length<cap b := by unfold cap;omega
    have hc : c.length<cap b := by unfold cap;omega
    have h := scan_frame a (encodeTuple [c]) (cap b) ha
    have h' := scan_frame c [] (cap b) hc
    simp only [List.append_nil] at h'
    have hx : x=a := by simp only [x,encodeTuple_cons,encodeTuple_nil,List.append_nil] at *;rw [h]
    have hy : y=c := by simp only [y,encodeTuple_cons,encodeTuple_nil,List.append_nil] at *;rw [h,h']
    rw [hx,hy,if_pos rfl]
    have dec : decodeTuple 2 (encodeTuple [a,c])=[a,c] := decodeTuple_encodeTuple [a,c]
    cases first <;> simp [field,dec]
  · have notPair : ¬∃ xs : List W,xs.length=2 ∧ encodeTuple xs=w := by
      rintro ⟨xs,ln,eq⟩
      rcases xs with _|⟨a,_|⟨c,_|⟨z,l⟩⟩⟩ <;> simp_all <;> exact valid a c eq.symm
    rw [if_neg (fun e => valid ⟨x,y,e⟩)]
    cases first <;> simp [field,decodeTuple,notPair]

theorem cost (b : ℕ) (first : Bool) : (router (route b first).block).cost≤routeK*(b+1)^4 :=
  cost_router _ (by cases first <;> exact of_decide_eq_true rfl)

end Foundations.SaltCollisionOutput
