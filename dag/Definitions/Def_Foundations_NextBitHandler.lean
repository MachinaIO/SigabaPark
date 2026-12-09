import Definitions.Def_Foundations_AdaptiveNextBit
import Definitions.Def_Foundations_StreamCipher_Handler
import SigabaNeoStd.Machines.Prog.Lookup

/-! An explicit unary-index oracle for Theorem 3.4. The fresh state contains
the challenge and its default target bit. After one valid request, a spent
flag prevents further disclosure. Both states have the same fixed length. -/
namespace Foundations.NextBitHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Inline Cslib Turing

def fresh (w : List Bool) := false :: (w ++ [w.headD false])
def spent (L : ℕ) (b : Bool) := true :: (List.replicate L false ++ [b])
def stateWord (w : List Bool) : Option ℕ → List Bool
  | none => fresh w
  | some i => spent w.length (w.getD i false)

def answer (L i : ℕ) : Prog 5 :=
  .prim (.tail 2) ⨾ NumberKit.moveN 1 2 i ⨾ .prim (.pop 2 3) ⨾
  putW 2 (true :: List.replicate L false) ⨾ .prim (.snocHead 2 3) ⨾ .prim (.clear 3)

def scan (L : ℕ) : ℕ → Prog 5
  | 0 => nop 3
  | n+1 => putW 3 (unary n) ⨾ .prim (.eq 0 3 4) ⨾
      .ifBit 4 (.prim (.clear 3) ⨾ .prim (.clear 4) ⨾ answer L n)
        (.prim (.clear 3) ⨾ .prim (.clear 4) ⨾ scan L n)
def program (L : ℕ) : Prog 5 := .ifBit 2 (nop 3) (scan L L)

theorem answer_law (w q : List Bool) (i : ℕ) (hi : i<w.length) :
    run (answer w.length i) (layout q [] (fresh w)) =
      layout q (w.take i) (spent w.length (w.getD i false)) := by
  have e : ((w++[w.headD false]).drop i).take 1 = [w.getD i false] := by
    rw [List.drop_append_of_le_length hi.le,List.getD_eq_getElem _ _ hi]
    rw [← (List.cons_getElem_drop_succ (h := hi))]
    rfl
  have t : (w++[w.headD false]).take i = w.take i := by simp [List.take_append_of_le_length hi.le]
  simp only [answer,run_seq,run_prim,Prim.apply,NumberKit.run_moveN (by decide : (1:Fin 5) ≠ 2),run_putW]
  funext j
  fin_cases j <;> simp [layout,fresh,spent,t,e,hi.le,-List.headD_eq_head?_getD,-List.getD_eq_getElem?_getD] <;> first | exact hi.le | simpa using congrArg (List.take 1) e

theorem scan_law (w q : List Bool) (n : ℕ) (hn : n ≤ w.length) :
    run (scan w.length n) (layout q [] (fresh w)) =
      if q=unary q.length ∧ q.length<n then
        layout q (w.take q.length) (spent w.length (w.getD q.length false))
      else layout q [] (fresh w) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have hc : Function.update (Function.update (Function.update (Function.update
        (layout (m := 2) q [] (fresh w)) 3 (unary n)) 4 [decide (q=unary n)]) 3 []) 4 [] =
        layout q [] (fresh w) := by funext j; fin_cases j <;> simp [layout]
    have step : run (scan w.length (n+1)) (layout q [] (fresh w)) =
        if q=unary n then run (answer w.length n) (layout q [] (fresh w)) else
          run (scan w.length n) (layout q [] (fresh w)) := by
      rw [scan,run_seq,run_putW,run_seq,run_prim,run_ifBit]
      have m : Function.update (layout (m := 2) q [] (fresh w)) 3 (unary n) 0 = q := by simp
      simp only [Prim.apply,Function.update_self,m,hd,List.headD_cons,decide_eq_true_eq,
        run_seq,run_prim,Prim.apply,hc]
    rw [step]
    by_cases h : q=unary n
    · have le : q.length=n := by simp [h,unary]
      have valid : q=unary q.length ∧ q.length<n+1 := ⟨by rwa [le],by omega⟩
      rw [if_pos h,if_pos valid,le,answer_law _ _ _ (by omega)]
    · have he : (q=unary q.length ∧ q.length<n+1) ↔ (q=unary q.length ∧ q.length<n) := by
        constructor
        · rintro ⟨eq,hl⟩; exact ⟨eq,by by_contra! hn; exact h (by rwa [show n=q.length by omega])⟩
        · rintro ⟨h₁,h₂⟩; exact ⟨h₁,by omega⟩
      rw [if_neg h,ih (by omega),if_congr he rfl rfl]

theorem program_law (p : PRG.Params) (w q : List Bool) (hw : w.length=p.outLen) (st : Option ℕ) :
    PMF.pure (run (program p.outLen) (layout q [] (stateWord w st))) =
      (PRG.predOracle p w (0,q) st).map (fun r => layout q r.1 (stateWord w r.2)) := by
  cases st with
  | none =>
    rw [program,run_ifBit]
    simp only [stateWord,layout_two,show hd (fresh w)=false from rfl,Bool.false_eq_true,ite_false]
    rw [← hw,scan_law _ _ _ le_rfl]
    unfold PRG.predOracle
    rw [← hw]
    split <;> simp only [PMF.pure_map,stateWord]
  | some i => simp [program,run_ifBit,stateWord,spent,PRG.predOracle]

end Foundations.NextBitHandler
