import Definitions.Def_Foundations_NextBitInline
import Definitions.Def_Foundations_TokenPrediction
/-! Boneh–Shoup Theorem 18.4. Listeners consume the next token, failed verification preserves it, and the first correct guess marks success. Both channels become inert after success or exhaustion. The simulator embeds the supplied adversary once and maintains a tagged stream in private oracle state. -/
namespace Foundations.StreamSessions
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Inline Cslib Turing
abbrev Word := List Bool
abbrev State := Option (List Word)
def packed (xs : List Word) : Word := xs.flatMap fun x => true::x
def enc : State → Word
  | none => [true]
  | some xs => false::packed xs
def step (o : Fin 2) (q : Word) : State → Word × State
  | none => ([],none)
  | some [] => ([],some [])
  | some (x::xs) => if o=0 then (x,some xs) else if q=x then ([true],none) else ([false],some (x::xs))
noncomputable def oracle (oq : Fin 2 × Word) (s : State) := PMF.pure (step oq.1 oq.2 s)
def ok (m L : ℕ) : State → Prop
  | none => True
  | some xs => (∀ x∈xs,x.length=m) ∧ (packed xs).length≤L

def listen (m L : ℕ) : Prog 5 := NumberKit.moveN 1 3 m ⨾ putW 2 [false] ⨾ NumberKit.moveN 2 3 L
def verify (m : ℕ) : Prog 5 := NumberKit.moveN 4 3 m ⨾ .prim (.eq 0 4 1) ⨾
  (.ifBit 1 (putW 2 [true]) (Prog.nop 2)) ⨾ .prim (.clear 4)
def program (m L : ℕ) (o : Fin 2) : Prog 5 :=
  .ifBit 2 (Prog.nop 3) (.prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾
    (.ifBit 3 (.prim (.tail 3) ⨾ (if o=0 then listen m L else verify m)) (Prog.nop 3)) ⨾ .prim (.clear 3))

theorem run_program (m L : ℕ) (o : Fin 2) (q : Word) (s : State) (h : ok m L s) :
    run (program m L o) (layout q [] (enc s)) =
      layout q (step o q s).1 (enc (step o q s).2) := by
  cases s with
  | none => simp [program,run_ifBit,enc,step,hd,run_nop]
  | some xs =>
    cases xs with
    | nil =>
      funext j;fin_cases j <;> simp [program,run_ifBit,run_seq,run_prim,Prim.apply,enc,step,packed,hd,run_nop,layout]
    | cons x xs =>
      have hl : x.length=m := h.1 x (.head _)
      have tail : (packed xs).length≤L := by
        have k := h.2
        change (true::(x++packed xs)).length≤L at k
        simp only [List.length_cons,List.length_append] at k;omega
      have take : (x++packed xs).take m=x := by rw [←hl,List.take_left]
      have drop : (x++packed xs).drop m=packed xs := by rw [←hl,List.drop_left]
      by_cases op : o=0
      · funext j;fin_cases j <;> simp [program,op,listen,step,enc,packed,run_seq,run_ifBit,run_prim,Prim.apply,
          NumberKit.run_moveN (show (1:Fin 5)≠3 by decide),NumberKit.run_moveN (show (2:Fin 5)≠3 by decide),run_putW,
          layout,hd,←hl,List.take_of_length_le tail,List.drop_eq_nil_of_le tail] <;>
          simpa [packed] using List.take_of_length_le tail
      · by_cases eq : q=x <;> funext j <;> fin_cases j <;>
          simp [program,op,verify,eq,step,enc,packed,run_seq,run_ifBit,run_prim,Prim.apply,
            NumberKit.run_moveN (show (4:Fin 5)≠3 by decide),run_putW,layout,hd,←hl,run_nop]

def count (m L : ℕ) := 2*m+2*L+24
def limit (L : ℕ) (A : Machine 2) := A.time+L+1
def clock (m L : ℕ) (A : Machine 2) := count m L*(2*(limit L A+count m L)+5)
theorem flags (m L : ℕ) (o : Fin 2) : (program m L o).LoopFree ∧ (program m L o).CoinFree ∧
    (program m L o).pcount≤count m L := by
  have a := NextBitHandler.moveFlags (1:Fin 5) 3 m
  have b := NextBitHandler.moveFlags (2:Fin 5) 3 L
  have c := NextBitHandler.moveFlags (4:Fin 5) 3 m
  have ac := NumberKit.coinFree_moveN (1:Fin 5) 3 m
  have bc := NumberKit.coinFree_moveN (2:Fin 5) 3 L
  have cc := NumberKit.coinFree_moveN (4:Fin 5) 3 m
  by_cases op : o=0
  · refine ⟨?_,?_,?_⟩
    · simp [program,op,listen,LoopFree,Prog.nop,loopFree_putW,a.1,b.1]
    · simp only [CoinFree] at *
      simp [program,op,listen,coinFreeB,ac,bc,putW,Prog.nop]
    · simp [program,op,listen,pcount,a.2,b.2,pcount_putW,Prog.nop,count];omega
  · refine ⟨?_,?_,?_⟩
    · simp [program,op,verify,LoopFree,Prog.nop,loopFree_putW,c.1]
    · simp only [CoinFree] at *
      simp [program,op,verify,coinFreeB,cc,putW,Prog.nop]
    · simp [program,op,verify,pcount,c.2,pcount_putW,Prog.nop,count];omega

noncomputable def routine (m L : ℕ) (A : Machine 2) (o : Fin 2) : Routine (2+3) :=
  Routine.ofXProg (.prog (program m L o)) (fun _ => limit L A)
theorem enc_len (m L : ℕ) (s : State) (h : ok m L s) : (enc s).length≤L+1 := by
  cases s with
  | none => simp [enc]
  | some xs => simpa [enc] using h.2
theorem handles (m L : ℕ) (A : Machine 2) :
    HandlesP A (routine m L A) oracle enc (ok m L) (clock m L A) 0 (max m 1) where
  runs o q s hq hs := by
    obtain ⟨lf,cf,cnt⟩ := flags m L o
    have e : XProg.law (.prog (program m L o)) (layout q [] (enc s)) =
        (oracle (o,q) s).map (fun z => layout q z.1 (enc z.2)) := by
      rw [Kit.law_eq_run_flat_of_coinFree (.prog (program m L o)) cf]
      simpa [oracle,XProg.flat] using congrArg PMF.pure (run_program m L o q s hs)
    rw [←e]
    apply (StreamCipher.Handler.runsIn_ofXProg (.prog (program m L o)) (ElGamalM.wf_of_lf _ lf) _
      (fun _ => limit L A) _ ?_).mono
    · change timeBoundT (program m L o) _ ≤ _
      apply (timeBoundT_le_pcount _ lf _ (fun _ => le_rfl)).trans
      simp only [Nat.zero_mul,Nat.add_zero,clock]
      gcongr
    · have z := enc_len m L s hs
      intro t;fin_cases t <;> simp [layout,limit] <;> omega
  inv o q s _ hs z hz := by
    have eq : z=step o q s := by simpa [oracle] using hz
    subst z
    cases s with
    | none => simp [step,ok]
    | some xs =>
      cases xs with
      | nil => simp [step,ok,packed]
      | cons x xs =>
        have hx := hs.1 x (.head _)
        have tail : (packed xs).length≤L := by
          have k := hs.2
          change (true::(x ++ packed xs)).length≤L at k
          simp only [List.length_cons,List.length_append] at k;omega
        by_cases op : o=0
        · exact (by simpa [step,op,hx,ok] using (show (∀ z∈xs,z.length=m) ∧ (packed xs).length≤L from
              ⟨fun z hz => hs.1 z (.tail _ hz),tail⟩))
        · by_cases e : q=x <;> simp [step,op,e,ok] at * <;> exact hs

noncomputable def compiled (m L : ℕ) (A : Machine 2) (publicInput : Word) :=
  A.inlineOracleInit (routine m L A) publicInput (L+1) (clock m L A) (max m 1)

theorem bridge (m L : ℕ) (A : Machine 2) (publicInput : Word) (xs : List Word) (valid : ok m L (some xs)) :
    (compiled m L A publicInput).run (enc (some xs)) =
      (A.runWith oracle publicInput (some xs)).map (fun z => pairOut z.1 (enc z.2)) := by
  unfold compiled
  simpa only [Nat.zero_mul,Nat.add_zero] using A.run_inlineOracleInitP (routine m L A) publicInput oracle enc (ok m L) (L+1) (clock m L A) 0 (max m 1)
    (handles m L A) (fun s hs => enc_len m L s hs) (some xs) valid _ rfl
noncomputable def factor (m L : ℕ) (A : Machine 2) (p : Word) :=
  initFactor (routine m L A) (clock m L A) (max m 1) p.length (L+1)
theorem cost (m L : ℕ) (A : Machine 2) (p : Word) :
    (compiled m L A p).cost ≤ factor m L A p * A.cost :=
  A.cost_inlineOracleInit_le (routine m L A) p (L+1) (clock m L A) (max m 1)
end Foundations.StreamSessions
