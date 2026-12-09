import Definitions.Def_Foundations_CramerShoup_RedPacketWeight
import Definitions.Def_Foundations_CramerShoup_RedSelectCall

/-! # Bounded physical return packets on arbitrary inliner inputs -/
namespace Foundations.CSM.TotalReturn
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath

variable (C : CramerShoup.Comp)
def limit := nn C - 1
def load (w : Word) := w.take (4*nn C+4+1)
def raw (w : Word) := w.take (limit C)
def pair (w : Word) : Word × Word :=
  let p := scan (nn C) (load C w)
  (raw C p.1,raw C (scan (nn C) p.2).1)

def route (init : Bool) : Move (nn C) :=
  if init then Move.takeWord 1 0 (by decide) (limit C) (Nat.sub_le ..)
  else (Move.softRead 3 0 (by decide) (by decide) (by decide)).seq <|
    (Move.softRead 4 0 (by decide) (by decide) (by decide)).seq <|
    (Move.takeWord 5 3 (by decide) (limit C) (Nat.sub_le ..)).seq <|
    (Move.takeWord 6 4 (by decide) (limit C) (Nat.sub_le ..)).seq <|
    (Move.write 1 5 (by decide)).seq (Move.write 1 6 (by decide))

noncomputable def machine (init : Bool) := Packed.wide C (route C init)

theorem raw_lt (w : Word) : (raw C w).length < nn C := by
  have h : 0 < nn C := by unfold nn Nb Sz; omega
  simp [raw,limit]; omega

theorem pair_lt (w : Word) : (pair C w).1.length < nn C ∧ (pair C w).2.length < nn C :=
  ⟨raw_lt C _,raw_lt C _⟩

theorem run (init : Bool) (w : Word) :
    (machine C init).run w = PMF.pure (if init then raw C w else encodeTuple [(pair C w).1,(pair C w).2]) := by
  have hw : Function.update (inputStore (0 : Fin 42) (load C w)) 2 [] = inputStore 0 (load C w) := by
    funext i; by_cases h : i = 2
    · subst i; simp [inputStore]
    · simp [Function.update_of_ne h]
  unfold load at hw
  rw [machine,Packed.wide,run_machBX_zero (route C init).block.shape,run_nop,run_nop,hw]
  have hlen (v : Word) : (raw C v).length ≤ nn C := (raw_lt C v).le
  have hlo : limit C ≤ nn C := Nat.sub_le ..
  have wr : (route C init).ready (inputStore 0 (load C w)) := by
    cases init <;> simp [route,Move.seq,Move.softRead,Move.takeWord,Move.write,inputStore,hlo,
      (show ∀ v : Word, (v.take (limit C)).length ≤ nn C from hlen)]
  change PMF.pure (Prog.run (route C init).block.prog (inputStore 0 (load C w)) 1) = _
  rw [(route C init).law _ wr]
  cases init <;> simp [route,Move.seq,Move.softRead,Move.takeWord,Move.write,inputStore,pair,raw,load,
    encodeTuple_cons,encodeTuple_nil,List.take_take,limit,Nat.min_eq_left (show nn C - 1 ≤ 4*nn C+4+1 by omega)]

theorem raw_id (w : Word) (h : w.length < nn C) : raw C w = w :=
  List.take_of_length_le (by unfold limit; omega)

theorem pair_id (a st : Word) (ha : a.length < nn C) (hs : st.length < nn C) :
    pair C (encodeTuple [a,st]) = (a,st) := by
  have hi : (encodeTuple [a,st]).length ≤ 4*nn C+4+1 := by simp [encodeTuple_cons,encodeTuple_nil]; omega
  unfold pair load; rw [List.take_of_length_le hi]
  simp [encodeTuple_cons,encodeTuple_nil,scan_frame,SelectCall.scan_single,
    ha,hs,raw_id C a ha,raw_id C st hs]

theorem bounded (init : Bool) : Bounded (fun C _ => machine C init) := by
  refine ⟨KMX*251^4,4,fun C t => ?_⟩
  apply PacketCode.general_cost C t 250
  cases init <;> simp only [route,Bool.false_eq_true,ite_true,ite_false,Move.seq,Move.softRead,Move.takeWord,
    Move.write,Route.seq,Route.read,Route.write] <;> decide

noncomputable def wrap (init : Bool) (M : Machine) := M.andThenLin (machine C init)

theorem bounded_wrap (init : Bool) {F : CramerShoup.Comp → ℕ → Machine} (h : Bounded F) :
    Bounded (fun C t => wrap C init (F C t)) := h.seq (bounded init)

theorem wrap_init (M : Machine) (x : Word) : (wrap C true M).run x = (M.run x).map (raw C) := by
  rw [wrap,Machine.run_andThenLin,← PMF.bind_pure_comp]; congr 1; funext w; exact run C true w

theorem wrap_step (M : Machine) (x : Word) : (wrap C false M).run x =
    ((M.run x).map (pair C)).map (fun p => encodeTuple [p.1,p.2]) := by
  rw [wrap,Machine.run_andThenLin,PMF.map_comp,← PMF.bind_pure_comp]; congr 1; funext w; exact run C false w

end Foundations.CSM.TotalReturn
