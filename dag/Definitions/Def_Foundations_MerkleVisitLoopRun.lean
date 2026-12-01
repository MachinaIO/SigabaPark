import Definitions.Def_Foundations_MerkleVisitLoopStep
/-! # Native assignment of every prefix in the requested Merkle path
The machine takes a chronological counter, a serialized pool and the existing
cache. Its finite control depends only on the depth, guess, and width bounds. -/
namespace Foundations.MerkleVisitLoopRun
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange MerkleVisitLoop
open MerkleSlotSimulation (Visits)
open MerkleVisitTable (rows payload)
open Cascade.RedLookup (tableWord)
def step (g : ℕ) (s : State) := match s.path,s.pool with
  | v::p,k::ks => next g s v k p ks
  | _,_ => s
def endState (g : ℕ) : ℕ → State → State
  | 0,s => s
  | d+1,s => endState g d (step g s)
def Safe (B g : ℕ) : ℕ → State → Prop
  | 0,s => Fits B s
  | d+1,s => Fits B s ∧ s.path≠[] ∧ s.pool≠[] ∧ Safe B g d (step g s)
theorem finishLaw (B g : ℕ) (s : State) (fit : Fits B s) :
    (finish B).ready (view g s) ∧ (finish B).act (view g s) 1=output s := by
  have i:=fit (unary s.i) (by simp [fields]);have p:=fit (encodeTuple s.pool) (by simp [fields]);have t:=fit s.tab (by simp [fields])
  simp [finish,output,Move.seq,Move.write,view,encodeTuple_cons,encodeTuple_nil,cap,List.append_assoc] <;> omega
theorem loopLaw (B g d : ℕ) (s : State) (safe : Safe B g d s) :
    (loop B d).ready (view g s) ∧ (loop B d).act (view g s) 1=output (endState g d s) := by
  induction d generalizing s with
  | zero => exact finishLaw B g s safe
  | succ d ih =>
    obtain ⟨fit,path,pool,rest⟩:=safe
    cases ps : s.path with
    | nil => exact False.elim (path ps)
    | cons v p =>
      cases ks' : s.pool with
      | nil => exact False.elim (pool ks')
      | cons k ks =>
        have h:=MerkleVisitLoopStep.advance B g s v k p ks ps ks' fit
        have nextEq : step g s=next g s v k p ks := by simp [step,ps,ks']
        have tail:=ih (step g s) rest
        rw [←nextEq] at h
        exact ⟨⟨h.1,h.2 ▸ tail.1⟩,by simpa only [MerkleVisitLoop.loop,Move.seq,h.2,endState] using tail.2⟩
noncomputable def machine (B g d : ℕ) := router (((init B g).seq (loop B d)).block)
theorem execute (B g d : ℕ) (s : State) (guess : g≤B) (safe : Safe B g d s) :
    (machine B g d).run (encodeTuple (fields s))=PMF.pure (output (endState g d s)) := by
  have fit : Fits B s:=by cases d with | zero=>exact safe | succ d=>exact safe.1
  have a:=MerkleVisitLoopStep.start B g s guess fit
  have z:=loopLaw B g d s safe
  have len : (encodeTuple (fields s)).length≤cap B := by
    have i:=fit (unary s.i) (by simp [fields]);have p:=fit (encodeTuple s.path) (by simp [fields])
    have k:=fit (encodeTuple s.pool) (by simp [fields]);have ch:=fit s.pk (by simp [fields])
    have t:=fit s.tab (by simp [fields]);have v:=fit s.prefixWord (by simp [fields])
    simp [fields,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.length_frame,cap];omega
  rw [machine,run_move ((init B g).seq (MerkleVisitLoop.loop B d)) _ len ⟨a.1,a.2 ▸ z.1⟩]
  simp only [Move.seq,a.2,z.2]

def keys (pool : ℕ → W × W) : ℕ → ℕ → List W
  | _,0 => []
  | i,d+1 => encodeTuple [(pool i).1,(pool i).2]::keys pool (i+1) d
def physical (pool : ℕ → W × W) (pk : W) (g : ℕ) (seen : Visits W) (v p : List W) (tail : List W) : State :=
  ⟨seen.length,encodeTuple v,p,keys pool seen.length p.length++tail,pk,tableWord (rows pool pk g 0 seen)⟩
theorem final (pool : ℕ → W × W) (pk : W) (g : ℕ) (seen : Visits W) (v p : List W) (tail : List W) :
    output (endState g p.length (physical pool pk g seen v p tail))=
      encodeTuple [unary (seen.length+p.length),encodeTuple tail,tableWord (rows pool pk g 0 (seen++IndexedSignatureTree.touched v p))] := by
  induction p generalizing seen v with
  | nil => simp [physical,keys,endState,output,IndexedSignatureTree.touched]
  | cons i p ih =>
    have inc : step g (physical pool pk g seen v (i::p) tail)=physical pool pk g (seen++[v]) (v++[i]) p tail := by
      simp [step,physical,keys,next,MerkleVisitTable.append,tableWord,rows,payload,GGMHM.encodeTuple_append',
        GGM.encE,encodeTuple_single]
    simp only [List.length_cons,endState,inc,ih];simp [IndexedSignatureTree.touched,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem assignment (B g : ℕ) (pool : ℕ → W × W) (pk : W) (seen : Visits W) (v p tail : List W)
    (guess : g≤B) (safe : Safe B g p.length (physical pool pk g seen v p tail)) :
    (machine B g p.length).run (encodeTuple (fields (physical pool pk g seen v p tail)))=
      PMF.pure (encodeTuple [unary (seen.length+p.length),encodeTuple tail,tableWord (rows pool pk g 0
        (seen++IndexedSignatureTree.touched v p))]) := by
  rw [execute B g p.length _ guess safe,final]
end Foundations.MerkleVisitLoopRun
