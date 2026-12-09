import Definitions.Def_Foundations_FDHSelectiveSuccess

open Foundations FDHSelectiveSuccess
open SigabaNeo Cslib ROM FDHPlantedInverter ROMKDF
open scoped ENNReal

/-- In the ROM the probability of a canonical target forgery returning the sampled root for the selected public key is at most the native inverter advantage in the TDF one-way game. -/
theorem solution (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (pk m input : Word)
    (A : Machine 2) (V : ℕ) (f : Word → Word)
    (law : ∀ a,a.length≤h.outLen → f a∈(TDF.eval p i pk a).support) (hm : m.length≤h.maxInput)
    (valid : ∀ t∈(TDF.draw p i).support,t.pk=pk → t.y.length=h.outLen ∧ (TDF.view p t).length≤V) :
    prob (transcripts h p i m input A f) (fun r => r.1.pk=pk ∧ r.2=encodeTuple [m,r.1.x]) ≤
      TDF.owAdv p i (inverter h p i pk m input A V) := by
  exact FDHSelectiveSuccess.success h p i pk m input A V f law hm valid
