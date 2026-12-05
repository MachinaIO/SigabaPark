import Definitions.Def_Foundations_ROMHashMachine
import Definitions.Def_Foundations_OPRFOneMorePreload

/-! # Native two-channel one-more challenge prefetch
One input bit requests one ticket. The controller sends an empty challenge on
channel zero and streams the entire reply, with tuple framing, to its output.
It has three control states and no work tapes. Channel one is reserved for
the solve phase. -/
namespace Foundations.OPRFOneMoreBankTape
open SigabaNeo Cslib Turing MultiTapeMachine ROM OPRFOneMorePreload OPRFOneMoreNativePorts OPRFOneMoreTapeView OPRFOneMoreClient
abbrev Phase := Fin 3
def act (d : SignType) (out : Option Bool) (next : Option Phase) : Turing.Action 0 Bool Phase :=
  ⟨d,fun _ => (none,0),out,next⟩
def move (d : SignType) (i : Fin 2) : SignType := if i=0 then d else 0
def tape : MultiTapePTM 0 Bool Phase (Fin 2) where
  initial := 0
  tr q inp _ ans _ :=
    if q=0 then match inp with
      | none => .step (act 0 none none) (fun _ => none) (move 0)
      | some _ => .query 0 1
    else if q=1 then match ans 0 with
      | none => .step (act 1 (some false) (some 0)) (fun _ => none) (move 0)
      | some _ => .step (act 0 (some true) (some 2)) (fun _ => none) (move 0)
    else .step (act 0 (ans 0) (some 1)) (fun _ => none) (move 1)

def clock (n L : ℕ) := n*(2*L+2)+1
noncomputable def machine (n L : ℕ) : Machine 2 := Machine.ofPTMOps tape (clock n L)
theorem cost (n L : ℕ) : (machine n L).cost = clock n L + (Machine.ofPTMOps tape 0).descLen := rfl

def cfg {x : Word} (q : Option Phase) (pos : Fin (x.length+2)) (rep : Word) (j : ℤ) (out : Word) :
    Config 0 Bool Phase (Fin 2) x :=
  ⟨⟨q,pos,fun _ _ => none,fun _ => 0,out⟩,fun i => if i=0 then ⟨[],rep,j⟩ else ⟨[],[],0⟩⟩

theorem step {x : Word} (q next : Option Phase) (pos : Fin (x.length+2)) (rep out : Word) (j : ℤ)
    (d ad : SignType) (o : Option Bool) :
    (cfg q pos rep j out).step (act d o next) (fun _ => none) (move ad)=
      cfg next (moveInputPos pos d) rep (j+ad) (out++o.toList) := by
  apply Config.ext
  · apply Cfg.ext <;> first | rfl | (funext i;exact i.elim0)
  · funext i;fin_cases i <;> simp [cfg,Config.step,move]

abbrev O (σ : Type) := Fin 2 × Word → StateT σ PMF Word
noncomputable def eval {σ : Type} {x : Word} (O : O σ) (n : ℕ) (c : Config 0 Bool Phase (Fin 2) x) (s : σ) :=
  ProbOracleComp.runWith O (tape.runOracleConfigFrom n c) s

theorem copy {σ : Type} {x : Word} (O : O σ) (pos : Fin (x.length+2)) (rep out : Word) (s : σ) (extra : ℕ)
    (tail : Word) : ∀ pre : Word,rep=pre++tail →
    eval O (2*tail.length+1+extra) (cfg (some 1) pos rep pre.length (out++ROMHashMachine.bits pre)) s =
    eval O extra (cfg (some 0) (moveInputPos pos 1) rep rep.length (out++MultiTapeTM.frame rep)) s := by
  induction tail with
  | nil =>
    intro pre h;simp only [List.append_nil] at h;subst pre
    unfold eval
    rw [show 2* ([]:Word).length+1+extra=extra+1 by simp;omega]
    rw [law_succ_det (q:=1) (action:=act 1 (some false) (some 0)) (symbol:=fun _=>none) (move:=move 0)
      _ _ _ _ _ rfl (by intro bit;simp [tape,cfg,Config.answerSymbols,Channel.answerSymbol]),step]
    simp [ROMHashMachine.bits,MultiTapeTM.frame,List.append_assoc]
  | cons b rest ih =>
    intro pre h
    have head (st : Phase) (o : Word) : (cfg (some st) pos rep pre.length o).answerSymbols 0 = some b := by
      simp [cfg,Config.answerSymbols,Channel.answerSymbol,h]
    unfold eval
    rw [show 2*(b::rest).length+1+extra=(2*rest.length+1+extra+1)+1 by simp;omega]
    rw [law_succ_det (q:=1) (action:=act 0 (some true) (some 2)) (symbol:=fun _=>none) (move:=move 0)
      _ _ _ _ _ rfl (by intro bit;simp [tape,head]),step]
    simp only [moveInputPos_zero,SignType.coe_zero,add_zero]
    rw [law_succ_det (q:=2) (action:=act 0 (some b) (some 1)) (symbol:=fun _=>none) (move:=move 1)
      _ _ _ _ _ rfl (by intro bit;simp [tape,head]),step]
    simpa [eval,ROMHashMachine.bits,List.append_assoc,moveInputPos_zero] using ih (pre++[b]) (by simpa using h)

end Foundations.OPRFOneMoreBankTape
