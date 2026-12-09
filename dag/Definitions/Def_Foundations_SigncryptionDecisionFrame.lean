import Definitions.Def_Foundations_SigncryptionVerifyRequest
import Definitions.Def_Foundations_IDWholeRelay
/-! # Total decision framing for probabilistic cross-sender checks
A blank word suppresses the external call. Any nonblank decision is
normalized to one frame, including on malformed source requests. -/
namespace Foundations.SigncryptionDecisionFrame
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
abbrev W := List Bool
def read (z : W) : Option W := if z=[] then none else some (MultiTapeTM.unframe z)
def norm (B : ℕ) (z : W) : Option W := if z=[] then none else some (scan (cap B) z).1
def prog (B : ℕ) : Move (cap B) :=
  (Move.equal 0 7 6).seq (Move.choose 6 (Move.copy 1 7)
    ((Move.softRead 3 0 (by decide) (by decide) (by decide)).seq (Move.write 1 3 (by decide))))
theorem normalize (B : ℕ) (z : W) (hz : z.length≤B) :
    (router (prog B).block).run z=PMF.pure (IDRequestRoute.optionWord (norm B z)) := by
  have len:=(scan_length (cap B) z).1
  unfold cap at len
  by_cases blank : z=[] <;> rw [run_move] <;>
    simp [prog,Move.seq,Move.equal,Move.choose,Move.copy,Move.softRead,Move.write,hd,inputStore,blank,
      norm,IDRequestRoute.optionWord,encodeTuple_single,cap] <;> omega
theorem round (r : Option W) : read (IDRequestRoute.optionWord r)=r := by
  cases r with
  | none => rfl
  | some w =>
    have pos : MultiTapeTM.frame w≠[] := by intro e;have h:=congrArg List.length e;simp at h
    simp [read,IDRequestRoute.optionWord,encodeTuple_single,pos]
noncomputable def machine (D : Machine) := D.andThenLin (router (prog D.time).block)
attribute [local irreducible] Machine.run Machine.andThenLin router
theorem canonical (D : Machine) (x w : W) (hw : w∈((machine D).run x).support) :
    w=IDRequestRoute.optionWord (read w) := by
  rw [machine,Machine.run_andThenLin,PMF.mem_support_bind_iff] at hw
  obtain ⟨z,hz,hw⟩:=hw
  rw [normalize _ _ (MLoop.length_le_time_of_mem_run _ _ _ hz),PMF.mem_support_pure_iff] at hw
  rw [hw,round]
end Foundations.SigncryptionDecisionFrame
