import Definitions.Def_Foundations_FDHSelectiveBits

open Foundations FDHSelectiveBits
open SigabaNeo Cslib ROM FDHPlantedCost FDHSelectiveSuccess

/-- A verifying canonical forgery at the planted message and selected public key in the ROM satisfies the TDF one-way bit bound with a uniform native inverter cost and zero additional probability loss. -/
theorem Foundations.FDHSelectiveBits.verifiedTargetForgery : ∃ K d : ℕ,∀ (u : Args) (f : Word → Word),
    (∀ a,a.length≤u.h.outLen → f a∈(TDF.eval u.p u.i u.pk a).support) →
    Function.Injective f → u.m.length≤u.h.maxInput →
    (∀ t∈(TDF.draw u.p u.i).support,t.pk=u.pk →
      t.x.length≤u.h.outLen ∧ t.y.length=u.h.outLen ∧ (TDF.view u.p t).length≤u.V) →
    TDF.OneWay u.p u.i →
    WinBits u.p.secBits (K*(width u+1)^d)
      (prob (transcripts u.h u.p u.i u.m u.input u.A f)
        (fun r => r.1.pk=u.pk ∧ ∃ z,r.2=encodeTuple [u.m,z] ∧ f z=r.1.y)) := by sorry
