import Definitions.Def_Foundations_IDSessionResume
import Definitions.Def_Foundations_IDBankCommit
/-! # Serialized persistent registers of the four-channel interpreter
The bank, supply of unused transcripts and chronological open records have
independent frame boundaries. An empty transcript is a valid first entry. -/
namespace Foundations.IDResumeRegisters
open SigabaNeo Cslib Turing.MultiTapeTM MerkleBounds IDHostCircuit IDNormalSlot
open IDNamedFork (C)
open SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM
open IDRequestRoute (slot)
def entry {h : ℕ} (a : W × C h) := encodeTuple [a.1,List.ofFn a.2]
def bank {r h : ℕ} (slots : Fin r → Slot h) := encodeTuple (List.ofFn fun j => slot (slots j))
def word {r h : ℕ} (s : IDSessionResume.State r h) :=
  encodeTuple [[s.1.1.1],bank s.1.1.2,encodeTuple s.1.2,encodeTuple (s.2.map entry)]
def packet {r h : ℕ} (q : W) (s : IDSessionResume.State r h) (c : C h) (hit : Bool) :=
  encodeTuple [q,word s,List.ofFn c,[hit]]
theorem bank_set {r h : ℕ} (slots : Fin r → Slot h) (j : Fin r) (v : Slot h) :
    bank (Function.update slots j v)=encodeTuple ((List.ofFn fun i => slot (slots i)).set j (slot v)) := by
  apply congrArg encodeTuple
  apply List.ext_getElem <;> simp only [List.length_ofFn,List.length_set]
  intro n hn hl
  simp only [List.getElem_ofFn,List.getElem_set]
  split
  next e => subst n;simp
  next e => simp [Function.update_of_ne (show (⟨n,hn⟩ : Fin r)≠j by intro eq;apply e;exact (congrArg Fin.val eq).symm)]
theorem headStream (ts : List W) : nth 0 (encodeTuple ts)=ts.headD [] := by cases ts <;> simp [nth_tuple,List.getD]
theorem tailStream (ts : List W) : dropFrame (encodeTuple ts)=encodeTuple ts.tail := by
  cases ts <;> simp [encodeTuple_cons,encodeTuple_nil,dropFrame]
theorem grow {h : ℕ} (l : List (W × C h)) (t : W) (c : C h) :
    encodeTuple ((l++[(t,c)]).map entry)=encodeTuple (l.map entry)++encodeTuple [entry (t,c)] := by
  simp [encodeTuple,List.flatMap_append]
end Foundations.IDResumeRegisters
