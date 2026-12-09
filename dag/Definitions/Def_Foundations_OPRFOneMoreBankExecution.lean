import Definitions.Def_Foundations_OPRFOneMoreBankTape

/-! # Joint law of physical challenge prefetch
The tape emits the serialized ticket vector in challenge order, and the
ordinary DH challenger records that same vector, with its solve count intact. -/
namespace Foundations.OPRFOneMoreBankExecution
open SigabaNeo Cslib Turing MultiTapeMachine ROM OPRFOneMorePreload OPRFOneMoreBankTape
open OPRFOneMoreNativePorts OPRFOneMoreClient
open OPRFOneMoreTapeView (Codec)

variable {G Y : Type}
def words (C : Codec G Y) (vs : List G) := encodeTuple (vs.map C.group)

theorem read (C : Codec G Y) (U : PMF G) (power : G → G) (L : ℕ) (width : ∀ g,(C.group g).length≤L)
    (x rest : Word) : ∀ (pre : Word) (eq : x=pre++rest) (out prev : Word) (j : ℤ) (l : Ledger G) (extra : ℕ),
    (eval (oracle C U power) (clock rest.length L+extra)
      (cfg (some 0) (⟨pre.length+1,by simp [eq] <;> omega⟩ : Fin (x.length+2)) prev j out) l).map
        (fun r => (r.1.tapes.output,r.2)) =
      (bank U rest.length).map fun xs => (out++words C xs,pad l xs) := by
  induction rest with
  | nil =>
    intro pre eq out prev j l extra
    simp only [List.append_nil] at eq;subst pre
    unfold eval
    rw [show clock ([]:Word).length L+extra=extra+1 by simp [clock];omega]
    rw [law_succ_det (q:=0) (action:=act 0 none none) (symbol:=fun _=>none) (move:=OPRFOneMoreBankTape.move 0)
      _ _ _ _ _ rfl (by intro bit;simp [tape,cfg,Cfg.inputSymbol_eq_inputAt,inputAt]),OPRFOneMoreBankTape.step,
      law_halted _ _ _ _ _ rfl]
    simp [bank,pad,words,cfg,encodeTuple]
  | cons b rest ih =>
    intro pre eq out prev j l extra
    let pos : Fin (x.length+2) := ⟨pre.length+1,by simp [eq] <;> omega⟩
    let n := clock rest.length L+extra+(2*L+1)
    have input : (cfg (some 0) pos prev j out).tapes.inputSymbol=some b := by
      rw [Cfg.inputSymbol_eq_inputAt];simp [cfg,pos,inputAt,eq]
    have time : clock (b::rest).length L+extra=n+1 := by simp [clock,n,Nat.succ_mul];omega
    change (eval _ _ (cfg (some 0) pos prev j out) l).map _=_
    rw [time,eval,Relay.law_succ_query (q:=0) (o:=0) (nx:=1) _ _ _ _ _ rfl (by intro bit;simp [tape,input])]  
    simp only [PMF.map_bind,oracle,ite_true,PMF.bind_map,bank,List.length_cons,PMF.map_bind,Function.comp_def]
    apply congrArg (PMF.bind U)
    funext v
    have receive : (cfg (some 0) pos prev j out).receive 0 1 (C.group v)=cfg (some 1) pos (C.group v) 0 out := by
      apply Config.ext
      · rfl
      · funext i;fin_cases i <;> simp [cfg,Config.receive]
    let new := {l with challenges:=l.challenges++[v]}
    let spare := clock rest.length L+extra+2*(L-(C.group v).length)
    have run := copy (oracle C U power) pos (C.group v) out new spare (C.group v) [] (by simp)
    have tim : 2*(C.group v).length+1+spare=n := by dsimp [n,spare];have := width v;omega
    rw [tim] at run
    have hn : moveInputPos pos 1 = (⟨(pre++[b]).length+1,by simp [eq] <;> omega⟩ : Fin (x.length+2)) := by
      refine (moveInputPos_pos_of_ne_right pos (by simp [pos,eq] <;> omega)).trans ?_
      apply Fin.ext;simp [pos]
    change (eval _ n ((cfg (some 0) pos prev j out).receive 0 1 (C.group v)) new).map _=_
    rw [receive]
    simp only [List.length_nil,Nat.cast_zero,ROMHashMachine.bits,List.flatMap_nil,List.append_nil] at run
    rw [run,hn]
    have tail := ih (pre++[b]) (by simpa using eq) (out++MultiTapeTM.frame (C.group v)) (C.group v) (C.group v).length new
      (extra+2*(L-(C.group v).length))
    rw [show spare=clock rest.length L+(extra+2*(L-(C.group v).length)) by dsimp [spare];omega,tail]
    simp [PMF.map_comp,Function.comp_def,pad,new,words,SigabaNeo.Tape.Prog.encodeTuple_cons,List.append_assoc]

theorem joint (C : Codec G Y) (U : PMF G) (power : G → G) (L n : ℕ) (width : ∀ g,(C.group g).length≤L)
    (l : Ledger G) :
    (machine n L).runWith (oracle C U power) (unary n) l =
      (bank U n).map fun xs => (words C xs,pad l xs) := by
  have init : tape.initialConfig (unary n) = cfg (some 0) (⟨1,by omega⟩ : Fin ((unary n).length+2)) [] 0 [] := by
    apply Config.ext
    · rfl
    · funext i;fin_cases i <;> rfl
  rw [machine,Machine.runWith_ofPTMOps,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,init]
  have h := read C U power L width (unary n) (unary n) [] (by simp) [] [] 0 l 0
  change (eval _ (clock n L) (cfg (x:=unary n) (some 0) ⟨1,by omega⟩ [] 0 []) l).map (fun r => (r.1.tapes.output,r.2)) = _
  simpa only [Prod.map, id_eq,List.length_nil,Nat.zero_add,unary,List.length_replicate,Nat.add_zero,List.nil_append,eval] using h

end Foundations.OPRFOneMoreBankExecution
