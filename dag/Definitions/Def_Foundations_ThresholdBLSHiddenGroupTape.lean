import Definitions.Def_Foundations_ThresholdBLSRosterRender
import Definitions.Def_Foundations_ThresholdBLSDisclose

/-! Copy an owner-grouped share only when its runtime row mask permits disclosure.
Each masked row contributes the encoding of an empty word inside its owner block. -/
namespace Foundations.ThresholdBLSHiddenGroupTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit GGMHM ElGamalM
abbrev Word := List Bool
abbrev Token := Option (Bool × Word)
def tag (ts : List Token) := ts.map Option.isSome
def mask (ts : List Token) := (ts.filterMap id).map Prod.fst
def payload (ts : List Token) := ((ts.filterMap id).map Prod.snd).flatten
def output (ts : List Token) := ts.flatMap (Option.elim' [false] fun x => frameBody (if x.1 then [false] else x.2))
def skipRow (w : ℕ) : Prog 42 := moveN 6 2 w ⨾ emitW 41 (frameBody [false])
def row (w : ℕ) : Prog 42 := .prim (.pop 3 5) ⨾ .ifBit 5 (skipRow w) (frameMoveN 41 2 w)
def step (w : ℕ) : Prog 42 := .ifBlank 1 (nop 41)
  (.prim (.pop 1 4) ⨾ .ifBit 4 (row w) (.prim (.snoc 41 false)))
def scan (w : ℕ) : ℕ → Prog 42
  | 0 => nop 41
  | n+1 => step w ⨾ scan w n
def space (w owners rows : ℕ) := 2*(owners+rows)+2*(rows*w)+2*rows+3
noncomputable def machine (w owners rows : ℕ) := parseM [1,2,3] (scan w (owners+rows)) (space w owners rows+1) (space w owners rows)
theorem exec (w n : ℕ) (ts : List Token) (pad : Word) (s : Store 42)
    (code : s 1=tag ts) (data : s 2=payload ts++pad) (bits : s 3=mask ts)
    (hw : ∀ b x,some (b,x)∈ts → x.length=w) (hn : ts.length≤n) :
    run (scan w n) s 41=s 41++output ts := by
  induction n generalizing ts s with
  | zero =>
    obtain rfl : ts=[] := List.length_eq_zero_iff.mp (by omega)
    simp [scan,output]
  | succ n ih =>
    cases ts with
    | nil => simp [scan,step,code,run_seq,run_ifBlank,tag,ih [] s code data bits hw (by simp),output]
    | cons a ts =>
      let t := run (step w) s
      have tw : ∀ b x,some (b,x)∈ts → x.length=w := fun b x hx => hw b x (.tail _ hx)
      have tn : ts.length≤n := by simpa using hn
      cases a with
      | none =>
        have h : t 1=tag ts ∧ t 2=payload ts++pad ∧ t 3=mask ts ∧ t 41=s 41++[false] := by
          simp [t,step,run_ifBlank,run_ifBit,run_seq,run_prim,Prim.apply,code,data,bits,tag,mask,payload,hd,Function.update_apply]
        rw [scan,run_seq,ih ts t h.1 h.2.1 h.2.2.1 tw tn,h.2.2.2]
        simp [output,List.append_assoc]
      | some p =>
        obtain ⟨b,x⟩ := p
        have hx := hw b x (.head _)
        have d : s 2=x++(payload ts++pad) := by simpa [payload,List.append_assoc] using data
        have hl : w≤(s 2).length := by simp [d,hx]
        have h : t 1=tag ts ∧ t 2=payload ts++pad ∧ t 3=mask ts ∧
            t 41=s 41++frameBody (if b then [false] else x) := by
          cases b <;> simp [t,step,row,skipRow,run_ifBlank,run_ifBit,run_seq,run_prim,Prim.apply,code,bits,
            tag,mask,hd,run_frameMoveN (by decide : (41:Fin 42)≠2),run_moveN (by decide : (6:Fin 42)≠2),
            Function.update_apply,run_emitW,hl,d,←hx]
        rw [scan,run_seq,ih ts t h.1 h.2.1 h.2.2.1 tw tn,h.2.2.2]
        simp [output,List.append_assoc]
theorem flags (w n : ℕ) : (scan w n).LoopFree ∧ (scan w n).CoinFree ∧ (scan w n).pcount≤1+n*(5*w+18) := by
  have mov := NextBitHandler.moveFlags (6:Fin 42) 2 w
  have st : (step w).LoopFree ∧ (step w).CoinFree ∧ (step w).pcount≤5*w+18 := by
    refine ⟨⟨trivial,trivial,⟨trivial,⟨mov.1,DHM.lf_emitW ..⟩,DHM.lf_frameMoveN ..⟩,trivial⟩,?_,?_⟩
    · simp only [step,row,skipRow,nop,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true]
      repeat' first | constructor | exact coinFree_moveN .. | exact coinFree_emitW .. | exact coinFree_frameMoveN .. | rfl
    · simp [step,row,skipRow,pcount,nop,DHM.pcount_frameMoveN,DHM.pcount_emitW,mov.2,frameBody];omega
  induction n with
  | zero => simp [scan,nop,LoopFree,CoinFree,coinFreeB,pcount]
  | succ n ih =>
    exact ⟨⟨st.1,ih.1⟩,by simpa [scan,CoinFree,coinFreeB] using And.intro st.2.1 ih.2.1,by
      simp only [scan,pcount,Nat.add_mul,one_mul];omega⟩
theorem runTape (w owners rows : ℕ) (ts : List Token) (pad : Word) (hw : ∀ b x,some (b,x)∈ts → x.length=w)
    (hn : ts.length≤owners+rows) (hd : (payload ts++pad).length≤rows*w) (hm : (mask ts).length≤rows) :
    (machine w owners rows).run (encodeTuple [tag ts,payload ts++pad,mask ts])=PMF.pure (output ts) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2.1 _ _
    [tag ts,payload ts++pad,mask ts] rfl
    (by intro y hy;simp only [List.mem_cons,List.not_mem_nil,or_false] at hy;rcases hy with rfl|rfl|rfl <;>
        (try simp only [tag,List.length_map]) <;> unfold space <;> omega)
    (by simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,tag,List.length_map];unfold space;omega)]
  exact congrArg PMF.pure (exec w _ ts pad _ rfl rfl rfl hw hn)
theorem cost (w owners rows : ℕ) :
    (machine w owners rows).cost≤KM*(space w owners rows+3*(8*(space w owners rows+1)+2)+(1+(owners+rows)*(5*w+18))+2)^2 := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  have h := (flags w (owners+rows)).2.2
  gcongr <;> first | exact h | decide
end Foundations.ThresholdBLSHiddenGroupTape
