import Definitions.Def_Foundations_EncryptThenSignChannel
import Definitions.Def_Foundations_SaltCollisionOutput

/-! # Strict ciphertext-forgery extraction on a tape
On a canonical ciphertext the machine attaches the protected recipient to the
signed message. Malformed two-field encodings give an empty output. -/
namespace Foundations.EncryptThenSignOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog CSM TDFExchange
abbrev W := List Bool
def route (b : ℕ) (rid : W) : Move (cap b) :=
  (Move.copy 3 0).seq <|
  (Move.softRead 4 3 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 5 3 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 6 4).seq <| (Move.copy 9 5).seq <|
  (Move.write 7 4 (by decide)).seq <| (Move.write 7 5 (by decide)).seq <|
  (Move.equal 0 7 8).seq <| Move.choose 8
    ((Move.literal 10 rid).seq <| (Move.write 11 6 (by decide)).seq <|
     (Move.write 11 10 (by decide)).seq <| (Move.write 1 11 (by decide)).seq (Move.write 1 9 (by decide)))
    (Move.clear 1)

noncomputable def extract (rid w : W) :=
  match decodeArgs 2 w with
  | some [c,s] => encodeTuple [encodeTuple [c,rid],s]
  | _ => []

theorem law (b : ℕ) (rid w : W) (hr : rid.length≤b) (hw : w.length≤b) :
    (router (route b rid).block).run w=PMF.pure (extract rid w) := by
  classical
  let x := (scan (cap b) w).1
  let y := (scan (cap b) (scan (cap b) w).2).1
  have h₁ := scan_length (cap b) w
  have h₂ := scan_length (cap b) (scan (cap b) w).2
  have hxw : x.length≤w.length := h₁.1
  have hyw : y.length≤w.length := h₂.1.trans h₁.2
  have sem : (router (route b rid).block).run w =
      PMF.pure (if w=encodeTuple [x,y] then encodeTuple [encodeTuple [x,rid],y] else []) := by
    rw [run_move]
    · simp [route,Move.seq,Move.softRead,Move.write,Move.copy,Move.equal,Move.clear,Move.literal,Move.choose,
        inputStore,x,y,encodeTuple_cons,encodeTuple_nil,hd] <;> split_ifs <;> rfl
    · unfold cap;omega
    · simp [route,Move.seq,Move.softRead,Move.write,Move.copy,Move.equal,Move.clear,Move.literal,Move.choose,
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
    rw [extract,show decodeArgs 2 (encodeTuple [a,c])=some [a,c] from CPACipher.decodeArgs_encodeTuple [a,c]]
  · rw [if_neg (fun e => valid ⟨x,y,e⟩)]
    unfold extract
    split
    · rename_i c sig eq
      have code:=(ElGamalE.eq_of_decodeArgs eq).1
      exact False.elim (valid ⟨c,sig,code.symm⟩)
    · rfl

theorem cost (b : ℕ) (rid : W) : (router (route b rid).block).cost≤routeK*(b+1)^4 :=
  cost_router _ (by exact of_decide_eq_true rfl)
end Foundations.EncryptThenSignOutput
