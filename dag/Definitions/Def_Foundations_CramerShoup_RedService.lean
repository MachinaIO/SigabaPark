import Definitions.Def_Foundations_CramerShoup_RedTotalReturn
import Definitions.Def_Foundations_CramerShoup_RedQueryBound

/-! # Reading the view and final witness from any bounded private tape -/
namespace Foundations.CSM.Service
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath
variable (C : CramerShoup.Comp)

inductive Kind | view | witness | discard

def path : Kind → List Direction
  | .view => field 1
  | .witness => field 0
  | .discard => []

def limit : Kind → ℕ
  | .view => redViewLen C
  | .witness => pairLen C
  | .discard => 0

theorem limit_le (k : Kind) : limit C k ≤ nn C := by
  cases k <;> simp [limit,redViewLen,pairLen,nn,Nb,Sz] <;> omega

def read (k : Kind) : Move (nn C) :=
  (Move.softRead 3 0 (by decide) (by decide) (by decide)).seq <|
  (project 4 3 (by decide) (by decide) (path k)).seq <|
  (Move.takeWord 5 4 (by decide) (limit C k) (limit_le C k)).seq <|
  (Move.write 1 5 (by decide)).seq (Move.write 1 3 (by decide))

noncomputable def body (k : Kind) := Packed.wide C (read C k)
def answer (k : Kind) (st : Word) := (follow (nn C) (path k) st).take (limit C k)

theorem run (k : Kind) (st q : Word) (hs : st.length < nn C) (hq : q.length ≤ nn C) :
    (body C k).run (encodeTuple [st,q]) = PMF.pure (encodeTuple [answer C k st,st]) := by
  let u := inputStore (0 : Fin 42) (encodeTuple [st,q])
  let s := (Move.softRead (n := nn C) 3 0 (by decide) (by decide) (by decide)).act u
  have h3 : s 3 = st := by simp [s,u,Move.softRead,inputStore,encodeTuple_cons,scan_frame,hs]
  have h1 : s 1 = [] := by simp [s,u,Move.softRead,inputStore]
  have h5 : s 5 = [] := by simp [s,u,Move.softRead,inputStore]
  have hp := project_spec (n := nn C) 4 3 (by decide) (by decide) (path k) s
    (by simp [s,u,Move.softRead,inputStore]) (by simp [s,u,Move.softRead,inputStore])
  have ha : (answer C k st).length ≤ nn C := (List.length_take_le ..).trans (limit_le C k)
  rw [body,Packed.wide_run _ _ _ (by simp [encodeTuple_cons,encodeTuple_nil]; omega)]
  · change PMF.pure (((read C k).act u) 1) = _
    simp only [read,Move.seq]
    simp only [show (Move.softRead (n := nn C) 3 0 (by decide) (by decide) (by decide)).act u = s from rfl]
    rw [hp.2,h3]
    simp [Move.takeWord,Move.write,h5,h1,h3,answer,encodeTuple_cons,encodeTuple_nil]
  · change (read C k).ready u
    simp only [read,Move.seq]
    simp only [show (Move.softRead (n := nn C) 3 0 (by decide) (by decide) (by decide)).act u = s from rfl]
    rw [hp.2,h3]
    simp [Move.takeWord,Move.write,Move.softRead,u,inputStore,h5,h3,hs.le,hp.1,limit_le]

theorem bounded (k : Kind) : Bounded (fun C _ => body C k) := by
  refine ⟨KMX*251^4,4,fun C t => ?_⟩; apply general_cost C t 250
  cases k <;> simp only [read,path,project,walk,step,field,List.replicate_succ,List.replicate_zero,
    List.nil_append,List.cons_append,Move.softRead,Move.seq,Move.takeWord,Move.write,Move.copy,Move.clear,
    Route.seq,Route.read,Route.write,Route.copy,Route.clear] <;> decide

end Foundations.CSM.Service
