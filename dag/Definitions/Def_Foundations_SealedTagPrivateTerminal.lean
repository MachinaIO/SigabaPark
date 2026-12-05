import Definitions.Def_Foundations_SealedTagStoredPad

/-! Search the private transcript and open the attempted payload on the same tapes. -/
namespace Foundations.SealedTagPrivateTerminal
open SigabaNeo Cslib Turing Tape Tape.Prog ElGamalM GlueP GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagRecordTape (privateWord)
open SealedTagHistorySearch (packed answer)
def chosen (iv : W) (rs : History) := rs.reverse.find? (fun r => r.iv==iv)
def run (B j n t : ℕ) := SealedTagHistorySearch.scan B j ⨾ .prim (.copy 6 41) ⨾ .prim (.copy 1 25) ⨾
  keepP [1,6] ⨾ SealedTagStoredPad.body B n t
theorem preserve (B j : ℕ) : (SealedTagHistorySearch.scan B j).Preserves 25 := by
  have op (o x : Fin 42) (a : (25:Fin 42)≠o) (b : (25:Fin 42)≠x) : (SealedTagHistorySearch.read o x B).Preserves 25 :=
    ⟨by simp [Preserves,Prim.writes,a],by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan],rdN_preserves a b (by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan]) _⟩
  have step : (SealedTagHistorySearch.step B).Preserves 25 :=
    ⟨op 4 3 (by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan]) (by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan]),by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan],op 6 5 (by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan]) (by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan]),by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan],by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan],by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan]⟩
  induction j with
  | zero => simp [SealedTagHistorySearch.scan,Prog.nop,Preserves,Prim.writes]
  | succ j ih => exact ⟨by simp [Preserves,Prim.writes,Prog.nop,SealedTagHistorySearch.scan],step,ih⟩
theorem valid (B j n t : ℕ) (iv u : W) (rs : History) (s : Store 42)
    (key : s 1=iv) (hist : s 3=packed rs) (payload : s 25=u) (init : s 41=[])
    (sz : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B) (hu : u.length≤B) (hn : u.length≤n)
    (hp : ∀ r∈rs,∀ v∈r.kept,v.2.length≤n) :
    (run B j n t).run s 41=SealedTagStoredPad.output t u (chosen iv rs) := by
  let r := chosen iv rs
  let w := (r.map privateWord).getD []
  have mem (x : Row) (h : x∈r) : x∈rs := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
  have bound : w.length≤B := by
    cases e : r with
    | none => simp [w,e]
    | some x => simpa [w,e] using fit x (mem x e)
  have H := SealedTagStoredPad.law B n t u r hu hn bound (fun x h => hp x (mem x h))
  change (SealedTagStoredPad.machine B n t).run (encodeTuple [u,w])=_ at H
  rw [SealedTagStoredPad.machine,run_parseM _ (by unfold Reserved;decide) _ (SealedTagStoredPad.shape ..).1
    (SealedTagStoredPad.shape ..).2 _ _ _ rfl (by intro a h;simp at h;rcases h with rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple'];omega)] at H
  let z := (SealedTagHistorySearch.scan B j).run s
  have out : z 41=w := by simpa [z,w,r,chosen,answer,init] using SealedTagHistorySearch.correct B j rs iv s sz fit key hist
  have saved : z 25=u := (run_of_preserves _ (SealedTagHistorySearch.shape ..).1 (preserve B j) _).trans payload
  let a := (Prim.copy (1:Fin 42) 25).apply ((Prim.copy (6:Fin 42) 41).apply z)
  have eq : (keepP [1,6]).run a=ld [1,6] [u,w] := by
    funext i
    by_cases h : i=1 <;> by_cases g : i=6 <;> simp_all [a,run_keepP,ld,updApp,Function.update_apply,Prim.apply]
  change (SealedTagStoredPad.body B n t).run ((keepP [1,6]).run a) 41=_
  rw [eq]
  simpa using congrArg PMF.support H
theorem shape (B j n t : ℕ) : (run B j n t).LoopFree ∧ (run B j n t).CoinFree := by
  have a := SealedTagHistorySearch.shape B j
  have b := SealedTagStoredPad.shape B n t
  exact ⟨⟨a.1,trivial,trivial,lf_keepP _,b.1⟩,by simpa [run,CoinFree,coinFreeB] using And.intro a.2 (And.intro (cf_keepP [1,6]) b.2)⟩
end Foundations.SealedTagPrivateTerminal
