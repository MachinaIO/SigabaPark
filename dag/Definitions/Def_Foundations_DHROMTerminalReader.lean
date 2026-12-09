import Definitions.Def_Foundations_ChapterThirteenPrivateStore
import Definitions.Def_Foundations_DHROMDecisionHash
import Definitions.Def_Foundations_ROMKDFReadHandler

/-! # A terminal log-processing port for interactive DH in the ROM
The private tape program decodes the serialized hash cache, runs a supplied
clocked machine on the complete framed public query history, and returns
its output while preserving the cache. -/
namespace Foundations.DHROMTerminalReader
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM ROMKDF CacheEncoding DHROMDecisionHash

theorem logCap (h : ROM.Params) (T : ℕ) (s : State) (hs : BoundedHost.Good h T T s) :
    (log s).length≤LogPort.cap T := by
  have bound (xs : List Word) (len : ∀ x∈xs,x.length≤T) :
      (encodeTuple xs).length≤xs.length*(2*T+1) := by
    induction xs with
    | nil => simp [encodeTuple_nil]
    | cons w ws ih =>
      have rest := ih (fun z hz => len z (List.mem_cons_of_mem _ hz))
      have item := len w (List.mem_cons_self ..)
      simp only [encodeTuple_cons,List.length_append,SigabaNeo.Tape.Prog.length_frame,List.length_cons,Nat.add_mul,one_mul]
      omega
  exact (bound _ hs.2.1).trans (Nat.mul_le_mul_right _ hs.1)

def frameBound (h : ROM.Params) (T : ℕ) := 2*(LogPort.cap T+space h T)+2
noncomputable def reader (h : ROM.Params) (T : ℕ) (P : Machine) :=
  ((LamportGenU.swapM (swapWidth h T)).andThenLin (ReadHandler.machine h T T T)).andThenLin
    (Carry.onFirst P (frameBound h T))

theorem readLaw (h : ROM.Params) (T : ℕ) (P : Machine) (q : Word) (s : State)
    (hq : q.length≤T) (hs : BoundedHost.Good h T T s) :
    (reader h T P).run (encodeTuple [enc T s,q])=
      (P.run (log s)).map (fun y => encodeTuple [y,enc T s]) := by
  have bound := size h T T s hs
  have logLen := logCap h T s hs
  rw [reader,Machine.run_andThenLin,Machine.run_andThenLin,LamportGenU.swap_run,PMF.pure_bind,
    ReadHandler.law _ _ _ _ _ _ (by omega) hs,PMF.pure_bind,List.take_of_length_le logLen]
  · apply Carry.run_onFirst_of
    · rfl
    · simp [GGM.length_encodeTuple',frameBound,space];omega
  · simp [GGM.length_encodeTuple',swapWidth,space];omega
end Foundations.DHROMTerminalReader
