import Definitions.Def_Foundations_ThresholdVESSSaltedROM

/-! Sequential dealer proofs use the same random-oracle table, including
previously occupied addresses. The statistical charge at a proof includes
all commitments programmed before it. -/
namespace Foundations.ThresholdVESSSharedTable
open SigabaNeo Cslib Cslib.Probability ROM ThresholdVESSProgrammedProof
open scoped ENNReal

theorem growth (draw : Word → PMF Word) (h : ROM.Params) (n : ℕ) (label : Word) (s : ROM.State)
    (v) (hv : v∈(sim draw h n label s).support) : v.2.table.length≤s.table.length+1 := by
  obtain ⟨salt,_,hc⟩ := (PMF.mem_support_bind_iff ..).mp hv
  obtain ⟨ch,_,hp⟩ := (PMF.mem_support_bind_iff ..).mp hc
  obtain ⟨proof,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hp
  by_cases fit : (addr label (head proof) salt).length≤h.maxInput <;> simp [write,fit,program,record]

noncomputable def run {α : Type} (step : α → ROM.State → PMF (Word × ROM.State)) :
    List α → ROM.State → PMF (List Word × ROM.State)
  | [],s => PMF.pure ([],s)
  | a::as,s => (step a s).bind fun v => (run step as v.2).map (fun z => (v.1::z.1,z.2))

theorem compose {α : Type} (real ideal : α → ROM.State → PMF (Word × ROM.State)) (rate error : ℝ≥0∞)
    (single : ∀ a (s : ROM.State),CloseTo (real a s) (ideal a s) (s.table.length*rate+error))
    (grow : ∀ a s v,v∈(ideal a s).support → v.2.table.length≤s.table.length+1)
    (as : List α) (s : ROM.State) :
    CloseTo (run real as s) (run ideal as s) (as.length*((s.table.length+as.length:ℕ)*rate+error)) := by
  induction as generalizing s with
  | nil => simpa [run] using CloseTo.refl (PMF.pure (([] : List Word),s))
  | cons a as ih =>
    let M := s.table.length+(a::as).length
    let δ := (M:ℝ≥0∞)*rate+error
    have h1 : CloseTo (real a s) (ideal a s) δ := (single a s).mono (by
      unfold δ;gcongr;unfold M;omega)
    have hh := h1.bind (δ:=(as.length:ℝ≥0∞)*δ) (f:=fun v => (run real as v.2).map (fun z => (v.1::z.1,z.2)))
      (g:=fun v => (run ideal as v.2).map (fun z => (v.1::z.1,z.2))) (by
        intro v hv
        apply ((ih v.2).map (fun z => (v.1::z.1,z.2))).mono
        have hle := grow a s v hv
        dsimp only [δ];gcongr;unfold M;simp;omega)
    change CloseTo _ _ (((a::as).length:ℝ≥0∞)*δ)
    simpa only [run,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using hh

end Foundations.ThresholdVESSSharedTable
