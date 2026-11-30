import Definitions.Def_Foundations_VerificationDenyHandler
import Definitions.Def_Foundations_GuardedPrefixMachine

/-! # Native countdown and absorbing capture for a verification selector (Theorem 6.1)
A live cursor contains a unary count. The selected call, including a signing
call, closes the cursor. Its payload is preserved on every subsequent call. -/
namespace Foundations.VerificationCapture
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open VerificationReplay (W)

inductive Cursor where
  | live (slots : ℕ)
  | closed (candidate : W)
def wire : Cursor → W
  | .live i => false::List.replicate i false
  | .closed w => true::w
def step : Cursor → Bool → W → Cursor
  | .closed v,_,_ => .closed v
  | .live 0,sign,w => .closed (if sign then [] else w)
  | .live (i+1),_,_ => .live i
def capture (C : ℕ) : Prog 42 := putW 41 [true] ⨾ .ifBit 2 (Prog.nop 41) (appendP 41 3 C)
def transition (C : ℕ) : Prog 42 := .ifBit 1 (.prim (.copy 41 1))
  (.prim (.tail 1) ⨾ .ifBlank 1 (capture C) (.prim (.copy 41 1)))

theorem shape (C : ℕ) : (transition C).LoopFree ∧ (transition C).CoinFree := by
  have k := coinFree_putW (41:Fin 42) [true]
  have h := coinFree_appendP (41:Fin 42) 3 C
  simp only [CoinFree] at *
  simp [transition,capture,LoopFree,coinFreeB,Prog.nop,loopFree_putW,loopFree_appendP,k,h]

theorem run (C : ℕ) (s : Store 42) (v : Cursor) (sign : Bool) (w : W)
    (a : s 1=wire v) (b : s 2=[sign]) (d : s 3=w) (len : w.length≤C) :
    (transition C).run s 41=wire (step v sign w) := by
  cases v with
  | closed v => simp [transition,run_ifBit,a,wire,step,hd,run_prim,Prim.apply]
  | live i =>
    cases i with
    | zero => cases sign <;> simp [transition,run_ifBit,run_ifBlank,run_seq,run_prim,capture,run_putW,
        run_nop,run_appendP (by decide : (41:Fin 42)≠3),Prim.apply,a,b,d,step,wire,hd,List.take_of_length_le len]
    | succ i => simp [transition,run_ifBit,a,wire,step,hd,run_seq,run_ifBlank,run_prim,Prim.apply,List.replicate_succ]

noncomputable def machine (C : ℕ) := parseM [1,2,3] (transition C) (C+2) (6*C+7)

theorem law (C : ℕ) (v : Cursor) (sign : Bool) (w : W) (hv : (wire v).length≤C) (hw : w.length≤C) :
    (machine C).cost≤KM*(6*C+7+3*(8*(C+2)+2)+(transition C).pcount+2)^2 ∧
    (machine C).run (encodeTuple [wire v,[sign],w])=PMF.pure (wire (step v sign w)) := by
  refine ⟨cost_parseM_le _ (shape ..).1 _ _,?_⟩
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> (first | omega | simp only [List.length_cons,List.length_nil] <;> omega))
    (by simp [GGM.length_encodeTuple'];omega)]
  exact congrArg PMF.pure (run C _ v sign w (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) hw)

def selected (a : List (Bool × W)) (i : ℕ) : Cursor :=
  match a with
  | [] => .live i
  | (sign,w)::xs => match i with
    | 0 => .closed (if sign then [] else w)
    | i+1 => selected xs i

theorem trace (a : List (Bool × W)) (i : ℕ) :
    a.foldl (fun s q => step s q.1 q.2) (.live i)=selected a i := by
  have held (w : W) (xs : List (Bool × W)) : xs.foldl (fun s q => step s q.1 q.2) (.closed w)=.closed w := by
    induction xs with
    | nil => rfl
    | cons q xs ih => exact ih
  induction a generalizing i with
  | nil => rfl
  | cons q xs ih => cases i with
    | zero => exact held _ xs
    | succ i => exact ih i
end Foundations.VerificationCapture
