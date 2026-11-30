import Definitions.Def_Foundations_CramerShoup_DecValue
import Definitions.Def_Foundations_CramerShoup_Answer

/-! # The line test used by KDF and cipher decryption

On two subgroup words and the sampled line exponent, the machine tests whether
the second word is the first raised to that exponent. This implements the
discrete-logarithm comparison in the off-line predicate on parsed group fields.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

def linePower : Instruction := ⟨.inr (C.P.elt 0),.inl 0,.inl 2⟩

def lineCompare : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  Move.equal 3 5 1

noncomputable def lineM := ((linePower C).machine C).andThenLin ((lineCompare C).machine C)

theorem bounded_lineM : Bounded (fun C _ => lineM C) := by
  apply Bounded.seq (Instruction.bounded linePower ?_) (bounded_route lineCompare ?_)
  · intro C; simp [linePower,Instruction.light,Select.opWeight]
  · intro C; change 8+(8+(8+1)) ≤ 1000; decide

theorem line_power_iff (hv : C.P.Valid) (α : ℕ) (ha : α < C.P.q)
    (v w : List Bool) (hg : CramerShoup.InG C v) (hh : CramerShoup.InG C w) :
    powerWord C (C.P.elt 0) v (ex C α) = w ↔
      CramerShoup.dlogOf C w = α * CramerShoup.dlogOf C v % C.P.q := by
  obtain ⟨ev,_⟩ := elt_dlogOf hv hg
  obtain ⟨ew,bw⟩ := elt_dlogOf hv hh
  have e : powerWord C (C.P.elt 0) v (ex C α) =
      C.P.elt (α * CramerShoup.dlogOf C v % C.P.q) := by
    rw [← ev,powerWord_elt C hv,val_ex C hv ha,elt_mod_q hv,Nat.zero_add,Nat.mul_comm]
    rw [ev]
  rw [e]
  constructor
  · intro he
    exact ElGamal.elt_injOn C.P hv bw (Nat.mod_lt _ hv.2.1.pos) (ew.trans he.symm)
  · intro he
    exact (congrArg C.P.elt he.symm).trans ew

theorem run_lineM_words (hv : C.P.Valid) (α : ℕ) (v w : List Bool)
    (rv : residue C v) (rw' : residue C w) :
    (lineM C).run (encodeTuple [v,w,ex C α]) =
      PMF.pure [decide (powerWord C (C.P.elt 0) v (ex C α) = w)] := by
  have hsz := width_le_Sz C
  have he : (ex C α).length ≤ 16 * Sz C := by simp [ex,length_toBits,W,DHM.DHImpl.W]; omega
  have hf : Fits C [v,w,ex C α] := by
    intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> have := rv.1 <;> have := rw'.1 <;> omega
  have ok : (linePower C).Valid C [v,w,ex C α] :=
    ⟨by change (C.P.elt 0).length < Nb C; rw [length_elt]; unfold Nb; omega,
      by simp [linePower,Select.Good],by simp [linePower,Select.Good],residue_elt C hv 0,rv,he⟩
  let z := powerWord C (C.P.elt 0) v (ex C α)
  have hz : z.length = C.P.width := length_toBits _ _
  have hstep := Instruction.run_machine C (linePower C) hv _ hf (by simp) ok
  change _ = PMF.pure (encodeTuple [z,v,w,ex C α]) at hstep
  rw [lineM,Machine.run_andThenLin,hstep,PMF.pure_bind,Move.run_machine]
  · simp [lineCompare,Move.seq,Move.read,Move.equal,inputStore,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single,List.append_assoc,z]
  · simp [encodeTuple_cons,encodeTuple_nil,hz,rv.1,rw'.1,nn,Nb]; omega
  · simp [lineCompare,Move.seq,Move.read,Move.equal,inputStore,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single,List.append_assoc,Nb,hz,rv.1,rw'.1] <;> omega

theorem run_lineM (hv : C.P.Valid) (α : ℕ) (ha : α < C.P.q)
    (v w : List Bool) (hg : CramerShoup.InG C v) (hh : CramerShoup.InG C w) :
    (lineM C).run (encodeTuple [v,w,ex C α]) =
      PMF.pure [decide (CramerShoup.dlogOf C w = α * CramerShoup.dlogOf C v % C.P.q)] := by
  have rv : residue C v := by obtain ⟨i,_,rfl⟩ := hg; exact residue_elt C hv i
  have rw' : residue C w := by obtain ⟨i,_,rfl⟩ := hh; exact residue_elt C hv i
  simp only [run_lineM_words C hv α v w rv rw',line_power_iff C hv α ha v w hg hh]

end Foundations.CSM
