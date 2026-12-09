import Definitions.Def_Foundations_Impl_NaorHiding
import Definitions.Def_Foundations_StreamCipher_Handler
import Definitions.Def_Foundations_StreamCipher_Post

/-! # Inlined handler for a Naor PRG distinguisher
The four well-formed queries are exactly the four pairs of single bits.
The handler compares the query tape to their constant encodings. A match
consumes the challenge; an invalid query preserves it. -/

namespace Foundations.NaorCommitment.Handler
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open NumberKit DHM StreamCipher

def code (i j : Bool) := encodeTuple [[i],[j]]
def lay (q a st : List Bool) : Store 6 := layout (m := 3) q a st

def answerP (p : PRG.Params) (r : List Bool) (i : Bool) : Prog 6 :=
  dropN 2 (2*(PRG.paramsWord p).length+1) ⨾ unframeN 1 2 p.outLen ⨾
  (if i then emitW 5 r ⨾ .prim (.carry OTP.xorOp 1 5) ⨾ .prim (.clear 5) else Prog.nop 1)

def clean : Prog 6 := .prim (.clear 3) ⨾ .prim (.clear 4)

def test (w : List Bool) (yes no : Prog 6) : Prog 6 :=
  emitW 3 w ⨾ .prim (.eq 0 3 4) ⨾ .ifBit 4 (clean ⨾ yes) (clean ⨾ no)

def pairs : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def scan (p : PRG.Params) (r : List Bool) (b : Bool) : List (Bool × Bool) → Prog 6
  | [] => Prog.nop 1
  | (i,j)::t => test (code i j) (answerP p r (if b then j else i)) (scan p r b t)

def program (p : PRG.Params) (r : List Bool) (b : Bool) : Prog 6 :=
  .ifBlank 2 (Prog.nop 1) (scan p r b pairs)

def selectList (q : List Bool) (b : Bool) : List (Bool × Bool) → Option Bool
  | [] => none
  | (i,j)::t => if q = code i j then some (if b then j else i) else selectList q b t

theorem selected_code (b i j : Bool) : selected b (0,code i j) = some (if b then j else i) := by
  simp [selected,code,StreamCipher.Handler.decodeArgs_two]

theorem select_eq (q : List Bool) (b : Bool) : selectList q b pairs = selected b (0,q) := by
  by_cases h0 : q = code false false
  · subst q; cases b <;> rw [selected_code] <;> rfl
  by_cases h1 : q = code false true
  · subst q; cases b <;> rw [selected_code] <;> rfl
  by_cases h2 : q = code true false
  · subst q; cases b <;> rw [selected_code] <;> rfl
  by_cases h3 : q = code true true
  · subst q; cases b <;> rw [selected_code] <;> rfl
  simp only [pairs,selectList,h0,h1,h2,h3,ite_false]
  cases hs : selected b (0,q) with
  | none => rfl
  | some x =>
    unfold selected at hs
    split at hs
    · rename_i i j he
      have hw := StreamCipher.Handler.decodeArgs_eq_some he
      cases i <;> cases j <;> simp_all [code]
    · contradiction

theorem test_run (w q st : List Bool) (yes no : Prog 6) :
    run (test w yes no) (lay q [] st) =
      run (if q = w then yes else no) (lay q [] st) := by
  have restore : Function.update (Function.update (Function.update (Function.update
      (lay q [] st) 3 w) 4 [decide (q=w)]) 3 []) 4 [] = lay q [] st := by
    funext j
    fin_cases j <;> simp [lay,layout]
  by_cases h : q = w <;>
    simp [test,clean,run_seq,run_emitW,run_ifBit,run_prim,Prim.apply,hd,lay,layout,h] at restore ⊢ <;>
    congr 1 <;> funext j <;> fin_cases j <;> simp [layout,Function.update_apply]

theorem answer_run (p : PRG.Params) (r z q : List Bool) (i : Bool) (hz : z.length = p.outLen) :
    run (answerP p r i) (lay q [] (PRG.challengeWord p z)) = lay q (mask r i z) [] := by
  have hd : (PRG.challengeWord p z).drop (2*(PRG.paramsWord p).length+1) = frame z ++ [] := by
    unfold PRG.challengeWord
    simp only [encodeTuple_cons,encodeTuple_nil,← Prog.length_frame,List.drop_left]
  simp only [answerP,run_seq,run_dropN]
  rw [← hz, run_unframeN (by decide : (1:Fin 6) ≠ 2) z [] _ (by simpa [lay,layout] using hd)]
  cases i <;> funext j <;> fin_cases j <;>
    simp [mask,lay,layout,run_seq,run_emitW,run_prim,Prim.apply,OTP.xorWord,Function.update_apply]

noncomputable def oracle (p : PRG.Params) (r : List Bool) (b : Bool) (q : Fin 1 × List Bool)
    (st : Option (List Bool)) : PMF (List Bool × Option (List Bool)) :=
  match st,selected b q with
  | some z,some i => PMF.pure (mask r i z,none)
  | _,_ => PMF.pure ([],st)

private theorem scan_run (p : PRG.Params) (r z q : List Bool) (b : Bool) (hz : z.length = p.outLen)
    (xs : List (Bool × Bool)) :
    run (scan p r b xs) (lay q [] (PRG.challengeWord p z)) =
      match selectList q b xs with
      | some i => lay q (mask r i z) []
      | none => lay q [] (PRG.challengeWord p z) := by
  induction xs with
  | nil => simp [scan,selectList]
  | cons ij t ih =>
    rcases ij with ⟨i,j⟩
    rw [scan,test_run]
    by_cases h : q = code i j <;> simp [selectList,h,answer_run _ _ _ _ _ hz,ih]

theorem program_run (p : PRG.Params) (r q : List Bool) (b : Bool) (st : Option (List Bool))
    (hs : InvSt p st) (o : Fin 1) :
    (XProg.prog (program p r b)).law (lay q [] (encSt p st)) =
      (oracle p r b (o,q) st).map (fun x => lay q x.1 (encSt p x.2)) := by
  have ao : o = 0 := Subsingleton.elim _ _
  subst o
  have cfA (i : Bool) : (answerP p r i).CoinFree := by
    cases i <;> simp [answerP,CoinFree,coinFreeB,Prog.nop]
    · exact ⟨coinFree_dropN _ _,cf_unframeN _ _ _⟩
    · exact ⟨coinFree_dropN _ _,cf_unframeN _ _ _,coinFree_emitW _ _⟩
  have cfS (xs : List (Bool × Bool)) : (scan p r b xs).CoinFree := by
    induction xs with
    | nil => rfl
    | cons ij t ih =>
      rcases ij with ⟨i,j⟩
      simpa [scan,test,clean,CoinFree,coinFreeB] using
        And.intro (coinFree_emitW (3:Fin 6) (code i j)) (And.intro (cfA (if b then j else i)) ih)
  have cf : (program p r b).CoinFree := by simpa [program,CoinFree,coinFreeB,Prog.nop] using cfS pairs
  change (program p r b).law _ = _
  rw [law_eq_run_of_coinFree _ cf]
  cases st with
  | none => simp [program,run_ifBlank,lay,layout,encSt,oracle]
  | some z =>
    have hn : PRG.challengeWord p z ≠ [] := by simp [PRG.challengeWord,encodeTuple_cons,frame_eq]
    have hv := scan_run p r z q b (hs z rfl) pairs
    simp only [program,run_ifBlank,encSt]
    rw [if_neg (by simpa [lay,layout] using hn),hv,select_eq]
    cases eqv : selected b (0,q) <;> simp [oracle,eqv,encSt]

private theorem answer_lf (p : PRG.Params) (r : List Bool) (i : Bool) : (answerP p r i).LoopFree := by
  cases i
  · exact ⟨lf_dropN _ _,lf_unframeN _ _ _,trivial⟩
  · exact ⟨lf_dropN _ _,lf_unframeN _ _ _,lf_emitW _ _,trivial,trivial⟩

private theorem answer_wf (p : PRG.Params) (r : List Bool) (i : Bool) : (answerP p r i).WF := by
  cases i
  · exact ⟨wf_dropN _ _,wf_unframeN _ _ _,trivial⟩
  · exact ⟨wf_dropN _ _,wf_unframeN _ _ _,wf_emitW _ _,trivial,trivial⟩

theorem program_lf (p : PRG.Params) (r : List Bool) (b : Bool) : (program p r b).LoopFree := by
  have h (xs) : (scan p r b xs).LoopFree := by
    induction xs with
    | nil => trivial
    | cons ij t ih => exact ⟨lf_emitW _ _,trivial,⟨⟨trivial,trivial⟩,answer_lf _ _ _⟩,⟨trivial,trivial⟩,ih⟩
  exact ⟨trivial,h _⟩

theorem program_wf (p : PRG.Params) (r : List Bool) (b : Bool) : (program p r b).WF := by
  have h (xs) : (scan p r b xs).WF := by
    induction xs with
    | nil => trivial
    | cons ij t ih => exact ⟨wf_emitW _ _,trivial,⟨⟨trivial,trivial⟩,answer_wf _ _ _⟩,⟨trivial,trivial⟩,ih⟩
  exact ⟨trivial,h _⟩

/-- Upper primitive count for all mask values and query choices. -/
def sizeBound (p : PRG.Params) := 4*(2*(PRG.paramsWord p).length + 4*p.outLen+32)+3

theorem count_le (p : PRG.Params) (r : List Bool) (b : Bool) (hr : r.length = p.outLen) :
    pcount (program p r b) ≤ sizeBound p := by
  cases b <;> simp [program,pairs,scan,test,clean,answerP,code,pcount,DHM.pcount_dropN,
    pcount_unframeN,pcount_emitW,Prog.nop,Prog.encodeTuple_cons,Prog.encodeTuple_nil,
    sizeBound,hr] <;> omega

noncomputable def routine (p : PRG.Params) (r : List Bool) (b : Bool) (_ : Fin 1) :
    Routine (3+3) := Routine.ofXProg (.prog (program p r b)) (fun _ => 0)

def q0 (p : PRG.Params) := sizeBound p * (2*(stBound p+sizeBound p)+5)
def q1 (p : PRG.Params) := 2*sizeBound p

theorem handles (p : PRG.Params) (r : List Bool) (b : Bool) (hr : r.length = p.outLen)
    (A : Machine 1) :
    HandlesP A (routine p r b) (oracle p r b) (encSt p) (InvSt p) (q0 p) (q1 p) p.outLen where
  runs o q st _ hs := by
    let w := lay q [] (encSt p st)
    let ℓ := fun i : Fin 6 => (w i).length
    have hl : ∀ i, ℓ i ≤ q.length+stBound p := by
      have he := length_encSt_le p st hs
      intro i; fin_cases i <;> simp [ℓ,w,lay,layout] <;> omega
    have ht := timeBoundT_le_pcount _ (program_lf p r b) ℓ hl
    have hcount := count_le p r b hr
    have htop : timeBoundT (program p r b) ℓ ≤ q0 p + q1 p * q.length := by
      refine ht.trans ?_
      calc
        _ ≤ sizeBound p*(2*(q.length+stBound p+sizeBound p)+5) :=
          Nat.mul_le_mul hcount (by omega)
        _ = _ := by unfold q0 q1; ring
    have h := StreamCipher.Handler.runsIn_ofXProg (.prog (program p r b)) (program_wf p r b)
      (fun _ => 0) ℓ w (fun _ => le_rfl)
    have h' := h.mono htop
    rw [show w = lay q [] (encSt p st) from rfl,program_run p r q b st hs o] at h'
    exact h'
  inv o q st _ hs x hx := by
    cases st with
    | none =>
      simp [oracle] at hx
      subst x
      exact ⟨(fun _ h => by cases h),by simp⟩
    | some z =>
      have hz := hs z rfl
      cases he : selected b (o,q) with
      | none =>
        simp [oracle,he] at hx
        subst x
        exact ⟨hs,by simp⟩
      | some i =>
        simp [oracle,he] at hx
        subst x
        refine ⟨(fun _ h => by cases h),?_⟩
        cases i <;> simp [mask,hz]

end Foundations.NaorCommitment.Handler
