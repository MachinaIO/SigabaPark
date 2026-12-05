import Definitions.Def_Foundations_SigmaMachineRewind
import Definitions.Def_Foundations_SigmaORView
import Definitions.Def_Foundations_MachineLoop

/-! # One step of the shared replay scheduler for Theorem 19.24
Pending positions occupy the front of the queue. Each replay returns a raw
success bit followed by a candidate witness. A miss preserves the queue. A
hit removes exactly one job and prepends its witness to the fixed-width result
buffer. When the queue is empty the result buffer stays unchanged. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaReplayQueue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigmaShares GQTape ShamirRoot RSAHashWires RSAHashStages
structure State where
  flags : Wd
  jobs : Wd
  results : Wd
def widths (B j a : ℕ) := [B,B*j,B*a]
def fields (s : State) := [s.flags,s.jobs,s.results]
def pack (s : State) := encodeTuple (fields s)
def Fits (B j a : ℕ) (s : State) := s.flags.length=B ∧ s.jobs.length=B*j ∧ s.results.length=B*a
def advance (j a : ℕ) (s : State) (z : Wd) : State :=
  ⟨s.flags.drop 1 ++ [false],s.jobs.drop j ++ List.replicate j false,
    z ++ s.results.take (s.results.length-a)⟩
def next (j a : ℕ) (s : State) (b : Bool) (z : Wd) := if s.flags.headD false && b then advance j a s z else s
def saveArg (j : ℕ) := Expr.take j (.reg 1)
def shift (B j a : ℕ) := tuple [.cat (.drop 1 (.reg 1)) (.literal [false]),
  .cat (.drop j (.reg 2)) (.literal (List.replicate j false)),
  .cat (.drop 1 (.reg 0)) (.take (B*a-a) (.reg 3))]
def stay := tuple [.reg 1,.reg 2,.reg 3]
noncomputable def live (B j a : ℕ) (R : Machine) :=
  let ks := widths B j a
  let ws := (a+1)::ks
  seq (save ks (saveArg j) (SigmaParallel.stage R))
    (branch (bytes ws) (route ws (shift B j a)) (route ws stay))
noncomputable def tick (B j a : ℕ) (R : Machine) :=
  branch (bytes (widths B j a)) (live B j a R) (route (widths B j a) .input)

theorem lengths {B j a : ℕ} {s : State} (h : Fits B j a s) : (fields s).map List.length=widths B j a := by
  simp [fields,widths,h.1,h.2.1,h.2.2]

theorem tick_run (B j a : ℕ) (R : Machine) (s : State) (h : Fits B j a s) (hp : 0<B)
    (μ : PMF (Bool × Wd)) (hr : R.run (s.jobs.take j)=μ.map (fun p => p.1::p.2))
    (hz : ∀ p∈μ.support,p.2.length=a) :
    (tick B j a R).M.run (pack s)=μ.map (fun p => pack (next j a s p.1 p.2)) := by
  have len := enc_len (fields s)
  rw [lengths h] at len
  have flag : hd (pack s).tail=s.flags.headD false := by
    obtain ⟨f,job,res⟩ := s
    cases f with
    | nil => simp [Fits] at h;omega
    | cons b bs => rfl
  change (pack s).length=bytes (widths B j a) at len
  rw [tick,branch_run _ _ _ _ len,flag]
  cases mode : s.flags.headD false with
  | false =>
    rw [if_neg (by decide)]
    have rt := route_run _ .input (fields s) (lengths h)
    simp only [next,mode,Bool.false_and,ite_false,eval] at *
    exact rt.trans (SigmaMachineRewind.fixed_map μ _).symm
  | true =>
    rw [if_pos rfl,live,ShamirRoot.seq,Machine.run_andThenLin,pack,save_law _ _ _ _ (lengths h)]
    have arg : eval id (encodeTuple (fields s)) (fields s) (saveArg j)=s.jobs.take j := rfl
    simp only [SigmaParallel.stage,arg] 
    rw [hr,PMF.map_comp,PMF.bind_map,←PMF.bind_pure_comp]
    apply RSATDF.MachAssembly.bind_congr_support
    rintro ⟨b,z⟩ ok
    let ws := (b::z)::fields s
    have lens : ws.map List.length=(a+1)::widths B j a := by simp [ws,hz _ ok,lengths h]
    have l := enc_len ws
    rw [lens] at l
    simp only [Function.comp_apply]
    rw [branch_run _ _ _ _ l]
    have bit : hd (encodeTuple ws).tail=b := rfl
    rw [bit]
    cases b
    · simpa [stay,eval,next,mode,pack,fields,ws] using route_run _ stay ws lens
    · have hit : next j a s true z=advance j a s z := by simp only [next,mode];rfl
      rw [hit]
      simpa [shift,eval,advance,pack,fields,ws,h.2.2] using route_run _ (shift B j a) ws lens
end Foundations.SigmaReplayQueue
